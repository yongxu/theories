// WEN4b + WEN5 Map-native, type-optional classical Wen executable parity & soundness suite.
// Verifies Stage 0 (daoli-stage0) <-> Stage 2 (wen-stage2) execution + audit JSON parity,
// bit-exact 3-stage self-hosting (wen-stage2.wasm == wen-stage3.wasm), type-optional single-sorted
// unfolding (一动), compositional single-char Map-native operators (不/大/小/同/且/并/或),
// erasure soundness (E-TYPE:MISMATCH), negative controls for removed pseudo-classical names,
// honest WASM machine substrate separation, and legacy ASCII/brace backward compatibility.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { bundle } from '../history/wen3-archive/wen-compiler/bundle.mjs';

assert.equal(process.versions.node.split('.')[0], '23', 'Run this harness with pinned Node 23');

const releaseDir = new URL('../target/wasm32-unknown-unknown/release/', import.meta.url);
const phase4bDir = new URL('../target/phase4b/', import.meta.url);
const canonDir = new URL('../examples/wen_exec_canon/', import.meta.url);
const utf8 = new TextDecoder('utf-8', { fatal: true });
const sha = (bytes) => createHash('sha256').update(bytes).digest('hex');

const kernelBytes = readFileSync(new URL('daoli_kernel_wasm.wasm', releaseDir));
assert.equal(kernelBytes.length, 178251, 'daoli_kernel_wasm.wasm byte length must stay frozen');
assert.equal(
  sha(kernelBytes),
  '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9',
  'daoli_kernel_wasm.wasm SHA-256 MUST stay 100% frozen',
);

const rustBytes = readFileSync(new URL('daoli_stage0_wasm.wasm', releaseDir));
assert.ok(WebAssembly.validate(rustBytes));
const rustMod = new WebAssembly.Module(rustBytes);
assert.deepEqual(WebAssembly.Module.imports(rustMod), []);

const stage2Bytes = readFileSync(new URL('wen-stage2.wasm', phase4bDir));
const stage3Bytes = readFileSync(new URL('wen-stage3.wasm', phase4bDir));
assert.equal(sha(stage2Bytes), sha(stage3Bytes), 'wen-stage2.wasm and wen-stage3.wasm must be bit-exact');
assert.equal(Buffer.compare(stage2Bytes, stage3Bytes), 0, 'stage 2 == stage 3 byte identity');
assert.ok(WebAssembly.validate(stage2Bytes));
const stage2Mod = new WebAssembly.Module(stage2Bytes);
assert.deepEqual(WebAssembly.Module.imports(stage2Mod), []);

function invoke(mod, op, input = '') {
  const e = new WebAssembly.Instance(mod).exports;
  const data = Buffer.isBuffer(input) ? input : Buffer.from(input, 'utf8');
  e.daoli_reset();
  const p = e.daoli_alloc(data.length) >>> 0;
  new Uint8Array(e.memory.buffer, p, data.length).set(data);
  const res = BigInt.asUintN(64, e.daoli_invoke(op, p, data.length));
  return Buffer.from(new Uint8Array(e.memory.buffer, Number(res >> 32n), Number(res & 0xffffffffn)));
}

function compile(mod, source, label) {
  const bytes = invoke(mod, 1, source);
  if (bytes[0] !== 0) {
    throw new Error(`${label} compile failed: ${bytes.toString('utf8', 0, 1024)}`);
  }
  assert.ok(WebAssembly.validate(bytes), `${label} failed WebAssembly.validate`);
  const compiled = new WebAssembly.Module(bytes);
  assert.deepEqual(WebAssembly.Module.imports(compiled), [], `${label} imports must be empty`);
  return { bytes, mod: compiled };
}

function json(mod, op, input = '') {
  return JSON.parse(utf8.decode(invoke(mod, op, input)));
}

function run(mod) {
  return new WebAssembly.Instance(mod).exports.run();
}

const scalar = (n) => {
  const b = Buffer.alloc(8);
  b.writeBigUInt64LE(BigInt(n));
  return b;
};
const integer = (n) => [[0, '', scalar(n)]];

function parity(name, program, samples) {
  const a = compile(rustMod, program, `Stage0 ${name}`);
  const b = compile(stage2Mod, program, `Stage2 ${name}`);
  for (const [op, input, expected] of samples) {
    const left = invoke(a.mod, op, input);
    const right = invoke(b.mod, op, input);
    assert.deepEqual(left, expected, `${name} Stage0 output mismatch`);
    assert.deepEqual(right, left, `${name} Stage2 / Stage0 parity mismatch`);
  }
  return { a, b };
}

function auditParity(name, program, expectedResultType, expectedAnfEff, expectedSitTaint = null) {
  const s0Audit = json(rustMod, 3, program);
  const s2Audit = json(stage2Mod, 2, program);
  const s0Entry = s0Audit.functions.find((f) => f.name === s0Audit.entry);
  const s2Entry = s2Audit.functions.find((f) => f.name === s2Audit.entry);
  assert.ok(s0Entry, `${name}: Stage0 audit entry missing`);
  assert.ok(s2Entry, `${name}: Stage2 audit entry missing`);
  assert.equal(s0Audit.entry, s2Audit.entry, `${name}: entry name parity`);
  assert.equal(s0Entry.result_type, expectedResultType, `${name}: Stage0 result_type`);
  assert.equal(s2Entry.result_type, expectedResultType, `${name}: Stage2 result_type`);
  assert.deepEqual(s0Entry.anf_eff, expectedAnfEff, `${name}: Stage0 anf_eff`);
  assert.deepEqual(s2Entry.anf_eff, expectedAnfEff, `${name}: Stage2 anf_eff`);
  if (expectedSitTaint !== null) {
    assert.deepEqual(s2Entry.situational_taint, expectedSitTaint, `${name}: Stage2 situational_taint`);
  }
  return { s0Audit, s2Audit, s0Entry, s2Entry };
}

const REMOVED_PSEUDO_CLASSICAL = [
  '整', '小整', '列', '闭函',
  '不大于', '余', '升', '异或', '左移', '右移',
  '小加', '小减', '小乘', '小除', '小余', '小同', '小小', '小且', '小或', '小异或', '小左移', '小右移',
  '字节建', '字节长', '字节取', '字节置', '字节取四', '字节置四', '字节取区', '字节切', '字节接', '字节同', '字节变长',
  '列建', '列长', '列成', '列推', '列接',
];

function assertPureMapNativeClassical(label, source) {
  for (const forbidden of [
    '{', '}', ';', ':', '->',
    ...REMOVED_PSEUDO_CLASSICAL,
    'i64', 'i32', 'Bytes', 'Vec', 'Bool', 'Closure', 'Prop', 'True', 'False',
    'fn ', 'let ', 'match ', 'if(', 'return ', 'lam(',
  ]) {
    assert.ok(!source.includes(forbidden), `${label} must not contain ${JSON.stringify(forbidden)}`);
  }
}

function assertHonestSubstrateBridge(label, source) {
  for (const forbidden of [
    '{', '}', ';', ':', '->',
    ...REMOVED_PSEUDO_CLASSICAL,
    'fn ', 'let ', 'match ', 'if(', 'return ', 'lam(',
  ]) {
    assert.ok(!source.includes(forbidden), `${label} must not contain ${JSON.stringify(forbidden)}`);
  }
  for (const required of [
    'bytes.from_buffer', 'bytes.len', 'bytes.get',
    'vec.new', 'vec.push', 'vec.bytes',
    'i32.mul', 'i32.xor',
  ]) {
    assert.ok(source.includes(required), `${label} must call honest WASM substrate primitive ${required}`);
  }
}

// 1. Canonical Example 01: honest WASM substrate bridge in type-optional classical Wen
const canonByteEmitter = readFileSync(new URL('01_classical_byte_emitter.wen', canonDir), 'utf8');
assertHonestSubstrateBridge('01_classical_byte_emitter.wen', canonByteEmitter);
parity('01_classical_byte_emitter.wen', canonByteEmitter, [
  // op=1, "abc": [op=1, len=3, 'a'^32='A'(65), 'b'^32='B'(66), 'c'^32='C'(67), fnv1a_32("abc")&0xff=0x0b(11)]
  [1, 'abc', Buffer.from([1, 3, 65, 66, 67, 11])],
  // op=0, "abc": [op=0, len=3, 'a'(97), 'b'(98), 'c'(99), fnv1a_32("abc")&0xff=0x0b(11)]
  [0, 'abc', Buffer.from([0, 3, 97, 98, 99, 11])],
  // op=1, "": [op=1, len=0, fnv1a_32("")&0xff=0xc5(197)]
  [1, '', Buffer.from([1, 0, 197])],
]);
auditParity(
  '01_classical_byte_emitter.wen',
  canonByteEmitter,
  'Bytes',
  { stratum: 'S1', offers: [], eff_vars: [] },
  { stratum: 'S1', offers: [], eff_vars: [] },
);
console.log('PASS WEN5-1: Canonical 01_classical_byte_emitter.wen honest WASM substrate bridge + audit parity');

// 2. Canonical Example 02: pure type-free Map-native classical Wen + epistemic erasure/taint boundary
const canonTotal = readFileSync(new URL('02_classical_adt_closure_taint.wen', canonDir), 'utf8');
assertPureMapNativeClassical('02_classical_adt_closure_taint.wen', canonTotal);
parity('02_classical_adt_closure_taint.wen', canonTotal, integer(42));
{
  const { s2Audit } = auditParity(
    '02_classical_adt_closure_taint.wen',
    canonTotal,
    'I64',
    { stratum: 'S2', offers: [7], eff_vars: [] },
    { stratum: 'S2', offers: [7], eff_vars: [] },
  );
  const keepFn = s2Audit.functions.find((f) => f.name === '留');
  assert.ok(keepFn, 'Stage2 audit must include 留');
  assert.deepEqual(keepFn.kept_premises, ['值'], '留 keeps computational 值');
  assert.deepEqual(keepFn.dropped_premises, ['命甲', '证'], '留 drops epistemic 命甲 and 证');
}
console.log('PASS WEN5-2: Canonical 02_classical_adt_closure_taint.wen Map-native + erasure/taint audit parity (42, offer [7])');

// 3. Type-optional single-sorted unfolding (一动): untyped params/ADTs/与/lambdas/HOF/PAP/ABI/Auto-first-arm match
parity('type-optional unfolding: bare params, bare ADT & 与 product, bare lambda, HOF 再施 & partial application', `
入口 主。
型 偶 曰 与(甲、乙)。
型 枝 曰 空、结(值、续)。
函 求和(链) 曰
  返 配 链 曰
    空 则 零、
    结(值、续) 则 加(值、求和(续))
  止。
函 再施(施、值) 曰 返 施(施(值))。
函 拆偶(项) 曰 返 配 项 曰 与(甲、乙) 则 加(甲、乙) 止。
函 主 曰
  令 偏加 曰 函(甲、乙) 曰 加(甲、乙)、
  令 加五 曰 偏加(5)、
  令 重 曰 再施(加五、10)、
  令 链和 曰 求和(结(3、结(4、结(5、空))))、
  令 偶和 曰 拆偶(与(4、6))、
  返 加(重、加(链和、偶和))。
`, integer(42));

{
  const autoFirstArm = `
入口 主。
型 选 曰 隐(值)、显(数)。
函 判(项) 曰
  返 配 项 曰
    隐(值) 则 值、
    显(数) 则 加(数、10)
  止。
函 主 曰
  令 甲 曰 判(隐(12))、
  令 乙 曰 判(显(20))、
  返 配 隐(加(甲、乙)) 曰
    隐(值) 则 值、
    显(数) 则 加(数、一)
  止。
`;
  parity('match with Auto first arm return inference', autoFirstArm, integer(42));
  auditParity(
    'match with Auto first arm return inference',
    autoFirstArm,
    'I64',
    { stratum: 'S1', offers: [], eff_vars: [] },
    { stratum: 'S1', offers: [], eff_vars: [] },
  );
}

parity('untyped 3-arg buffer ABI + fullwidth punctuation + 「...」 strings + honest bytes.*/vec.* substrate', `
入口 主。
函 主（操、址、长） 曰
  令 入文 曰 bytes.from_buffer（址、长）、
  令 改文 曰 bytes.set（入文、零、操）、
  令 表 曰 vec.new（8）、
  令 推后 曰 vec.push（vec.push（表、bytes.len（入文））、42）、
  令 示 曰 bytes.put_u32_le（bytes.alloc（6）、一、4294967552）、
  令 同否 曰 bytes.eq（bytes.slice（入文、零、一）、bytes.slice（入文、零、一））、
  令 变 曰 bytes.leb128（128）、
  令 终值 曰 加（bytes.u32_le（示、一）、加（vec.len（推后）、加（同否、bytes.len（变））））、
  令 首字节 曰 若（同（终值、261）、bytes.slice（改文、零、2）、bytes.slice（改文、零、一））、
  返 bytes.concat（首字节、「见道　文」）。
`, [
  [65, 'xy', Buffer.from('Ay见道　文')],
  [90, 'qr', Buffer.from('Zr见道　文')],
]);
console.log('PASS WEN5-3: Type-optional single-sorted unfolding (一动), Auto-first-arm match, & untyped 3-arg buffer ABI parity');

// 4. Compositional single-char Map-native operators, true boolean 且/并/或, unbound constants, L-to-R eval & taint
parity('compositional single-char Map-native operators & true boolean 且/并/或 exact truth table', `
入口 主。
函 主 曰
  令 组甲 曰 加(同(不(零)、一)、加(同(不(5)、零)、加(同(大(5、3)、一)、加(同(大(3、3)、零)、同(大(2、5)、零)))))、
  令 组乙 曰 加(同(不(大(3、5))、一)、加(同(不(大(4、4))、一)、加(同(不(大(5、3))、零)、加(同(不(小(5、3))、一)、同(不(小(4、4))、一)))))、
  令 组丙 曰 加(同(不(小(3、5))、零)、加(同(不(同(3、4))、一)、加(同(不(同(4、4))、零)、加(同(且(2、4)、一)、同(并(2、4)、一)))))、
  令 组丁 曰 加(同(且(零、4)、零)、加(同(且(4、零)、零)、加(同(并(零、4)、零)、加(同(或(零、5)、一)、加(同(或(5、零)、一)、加(同(或(2、4)、一)、同(或(零、零)、零)))))))、
  返 加(组甲、加(组乙、加(组丙、组丁)))。
`, integer(22));

parity('unbound 一/零/然/否/固然 + arithmetic 加/减/乘/除 + epistemic strata 命/型/固/悖/然否 + legacy 字节', `
入口 主。
函 留(命甲 为 命、值、证 为 命甲) 曰 返 值。
函 判层(命甲 为 命、证 为 命甲、型乙 为 型、固丙 为 固、判 为 然否、文 为 字节) 曰
  返 加(判、bytes.len(文))。
函 备悖(假 为 悖) 曰 返 42。
函 主 曰
  令 证固 为 固 曰 固然、
  令 层值 曰 判层(固、固然、然否、证固、然、字节(「道」))、
  令 留值 曰 留(固、一、证固)、
  令 算值 曰 加(减(乘(6、7)、除(21、3))、加(零、加(否、加(然、一))))、
  返 加(层值、加(留值、算值))。
`, integer(42));

{
  const opTaintProg = `
入口 主。
函 主 曰
  令 甲 曰 大(染(1、5)、染(2、3))、
  令 乙 曰 且(染(3、2)、染(4、4))、
  令 丙 曰 并(染(5、6)、染(6、8))、
  令 丁 曰 或(染(7、零)、染(8、5))、
  令 戊 曰 不(染(9、零))、
  返 加(甲、加(乙、加(丙、加(丁、戊))))。
`;
  parity('taint preservation across both operands of 大/且/并/或 and operand of 不', opTaintProg, integer(5));
  auditParity(
    'taint preservation across 大/且/并/或/不',
    opTaintProg,
    'I64',
    { stratum: 'S2', offers: [1, 2, 3, 4, 5, 6, 7, 8, 9], eff_vars: [] },
  );
}

parity('strict left-to-right operand evaluation order on 大/且/并/或/不', `
入口 主。
函 记(格、值) 曰
  令 写 曰 bytes.set(格、零、值)、
  返 bytes.get(写、零)。
函 主 曰
  令 格 曰 bytes.alloc(一)、
  令 判大 曰 大(记(格、10)、记(格、20))、
  令 终大 曰 加(判大、bytes.get(格、零))、
  令 判且 曰 且(记(格、2)、记(格、4))、
  令 终且 曰 加(判且、bytes.get(格、零))、
  令 判并 曰 并(记(格、6)、记(格、8))、
  令 终并 曰 加(判并、bytes.get(格、零))、
  令 判或 曰 或(记(格、零)、记(格、5))、
  令 终或 曰 加(判或、bytes.get(格、零))、
  令 判不甲 曰 不(记(格、零))、
  令 终不甲 曰 加(判不甲、bytes.get(格、零))、
  令 判不乙 曰 不(记(格、一))、
  令 终不乙 曰 加(判不乙、bytes.get(格、零))、
  返 加(终大、加(终且、加(终并、加(终或、加(终不甲、终不乙)))))。
`, integer(42));
console.log('PASS WEN5-4: Compositional single-char operators (不/大/小/同/且/并/或), true boolean, L-to-R eval & taint parity');

// 5. Nested 配, parenthesized 令 block, postfix calls, zero-arg syntax, compound idents, shadowing & regressions
parity('nested 配, parenthesized 令 block, postfix calls, classical lambdas & zero-arg syntax', `
入口 主。
型 色 曰 红、蓝(量)。
型 盒 曰 空、装(内)。
函 取加(甲) 曰 返 函(乙) 曰 加(甲、乙)。
函 常值 至 然否 曰 返 5。
函 无饰 曰 返 2。
函 零参() 曰 返 3。
函 主 曰
  令 首 曰 (令 甲 曰 常值()、返 加(甲、加(无饰()、零参())))、
  令 盒值 曰 装(蓝(10))、
  令 嵌套 曰 配 盒值 曰
    空 则 零、
    装(色值) 则 配 色值 曰 红 则 一、蓝(量) 则 加(量、配 蓝(2) 曰 红 则 零、蓝(次) 则 次 止) 止
  止、
  令 闭值 曰 (配 盒值 曰 空 则 函(值) => 值、装(实) 则 函(乙) 曰 加(10、乙) 止)(5)、
  令 后调 曰 配 空 曰 空 则 函(乙) 曰 加(4、乙)、装(实) 则 函(乙) 曰 乙 止(一)、
  返 加(首、加(嵌套、加(闭值、后调)))。
`, integer(42));

parity('compound identifiers 无为/法则/止步/自至/子曰 never split', `
入口 主。
函 无为(法则) 曰
  令 止步 曰 加(法则、一)、
  令 自至 曰 加(止步、2)、
  返 加(自至、10)。
函 子曰 曰 返 29。
函 主 曰 返 加(无为(零)、子曰())。
`, integer(42));

parity('local variable and ADT ctor shadowing of 零/然/否/一 + local closure shadowing of 加', `
入口 主。
型 象 曰 零、然(实)、一(左、右)。
函 原加(甲、乙) 曰 返 加(甲、乙)。
函 主 曰
  令 否 曰 40、
  令 初 曰 然(否)、
  令 和 曰 配 初 曰
    零 则 0、
    然(实) 则 配 一(实、2) 曰 零 则 0、然(内) 则 内、一(甲、乙) 则 原加(甲、乙) 止、
    一(甲、乙) 则 1
  止、
  令 加 曰 函(甲、乙) 曰 原加(甲、乙)、
  返 加(和、0)。
`, integer(42));

parity('audit regressions: brace-lambda match scrutinee, 字节(...) wrapper, honest 攻(固、固然) & 止/则/返 idents', `
入口 主。
型 Box 曰 空、装(内)。
型 态 曰 则。
函 留(命甲 为 命、值、证 为 命甲) 曰 返 值。
函 攻(固 为 命、证 为 固) 曰 返 留(固、42、证)。
函 加甲(甲) 曰 令 返 曰 3、返 返。
函 加乙(甲) 曰 令 返 曰 3、返 (返)。
函 主 曰
  令 甲 曰 配 lam(x){返 装(x);}(20) 曰 空 则 0、装(内) 则 内 止、
  令 乙 曰 bytes.len(字节(「见道」))、
  令 丙 曰 攻(固、固然)、
  令 止 曰 2、
  令 返 曰 2、
  返 加(甲、加(乙、加(减(丙、36)、加(加(止、返)、加(加甲(0)、加(加乙(0)、配 则 曰 则 则 0 止))))))。
`, integer(42));
console.log('PASS WEN5-5: Nested 配, postfix calls, compound idents, shadowing & audit regressions parity');

// 6. Legacy ASCII & brace/semicolon backward compatibility
parity('legacy ASCII & brace/semicolon backward compatibility', `
entry main;
inductive Pair { MkPair(a: i64, b: i64); }
fn keep(P: Prop, x: i64, h: P) -> i64 { return x; }
fn apply1(f: Closure, x: i64) -> i64 { return f(x); }
fn main() -> i64 {
  let p: Pair = promote(MkPair(4, 2));
  let b: Bytes = bytes [65, 66, 67];
  let b2: 字节 = bytes.concat(b, "d");
  let v: Vec = vec.push(vec.new(4), 9);
  let flag: Bool = le(4, 4);
  let bw: i64 = and(or(4, 2), shl(shr(6, 1), 1));
  let xr: i64 = xor(13, 7);
  let rm: i64 = rem(17, 5);
  let w32: i32 = i32.xor(5, 3);
  let ev: i64 = keep(True, Eq.rec(1), proof);
  let c: i64 = apply1(lam(n: i64) { return add(n, 3); }, 2);
  return match p {
    MkPair(a, y) => add(add(a, y), add(add(bytes.len(b2), vec.len(v)),
      add(add(flag, bw), add(add(xr, rm), add(w32, add(ev, c))))));
  };
}
`, integer(42));
console.log('PASS WEN5-6: Legacy ASCII & brace/semicolon backward compatibility parity');

// 7. K-ATK-15 source mutation verified on classical brace/semicolon-free Wen calling honest substrate xor
{
  const src = bundle();
  const mutatedSrc = src
    .replace('函 xorOpcode() -> i64 { 返 133; }', '函 xorOpcode() -> i64 { 返 132; }')
    .replace('6A.1', '6A.2');
  const s1Mut = compile(rustMod, mutatedSrc, 'Stage1 mutated').mod;
  const s2Mut = compile(s1Mut, mutatedSrc, 'Stage2 mutated').mod;
  const s3Mut = compile(s2Mut, mutatedSrc, 'Stage3 mutated').mod;
  assert.equal(sha(invoke(s1Mut, 1, mutatedSrc)), sha(invoke(s2Mut, 1, mutatedSrc)));
  assert.ok(s3Mut instanceof WebAssembly.Module);
  const xorProg = '入口 主。函 主 曰 返 xor(13、7)。';
  assert.equal(run(compile(stage2Mod, xorProg, 'baseline xor').mod), 10n);
  assert.equal(run(compile(s2Mut, xorProg, 'mutated xor').mod), 15n);
  console.log('PASS WEN5-7: K-ATK-15 classical xor(13、7) mutation 10 -> 15 + mutated 3-stage bit-exact self-hosting');
}

// 8. Stage 0 classical 数 / 限数 BigNat + 别名 / 命题 / 内存 (honest Nat.* / Fin.* substrate)
{
  const natProg = `
入口 主。
内存 16。
别名 真判 曰 然否。
命题 恒真。
函 主 为 数 曰
  令 丙 为 限数 曰 Fin.mk(2、5)、
  令 大数 为 数 曰 Nat.add(100000000000000000000、Nat.mul(Nat.of_u64(20)、Nat.succ(Nat.of_u64(零))))、
  令 同否 为 真判 曰 Nat.eq(大数、100000000000000000020)、
  令 变小 为 真判 曰 Nat.lt(Nat.pred(丙)、Nat.from_decimal(「9」))、
  返 若(且(同否、变小)、Nat.add(大数、Fin.val(Nat.pred(丙)))、Nat.of_u64(零))。
`;
  const compiled = compile(rustMod, natProg, 'Stage0 classical Nat/Fin');
  const out = utf8.decode(invoke(compiled.mod, 0, ''));
  assert.equal(out, '100000000000000000021', 'Stage0 classical Nat exact decimal');
  for (const [label, invalidStage0, expectedCode] of [
    ['alias overriding 固', '别名 固 曰 然否。入口 主。函 主 曰 返 一。', 'E-NAME:DUPLICATE'],
    ['alias overriding True', 'alias True = i64; fn main() -> i64 { return 1; }', 'E-NAME:DUPLICATE'],
    ['prop overriding 命', '命题 命。入口 主。函 主 曰 返 一。', 'E-NAME:DUPLICATE'],
    ['removed Stage0 compound Nat alias 数加', '入口 主。函 主 为 数 曰 返 数加(Nat.of_u64(一)、Nat.of_u64(一))。', 'E-NAME:UNKNOWN'],
  ]) {
    assert.equal(json(rustMod, 1, invalidStage0).error?.code, expectedCode, `Stage0 must reject: ${label}`);
  }
  console.log('PASS WEN5-8: Stage 0 classical 数/限数 + honest Nat.*/Fin.* substrate & Stage 0 negative controls');
}

// 9. Soundness & erasure boundary: exact E-TYPE:MISMATCH in BOTH Stage 0 and Stage 2
for (const [label, invalid] of [
  ['erased proof 固然 passed to untyped fn param', '入口 主。函 吃(甲) 曰 返 42。函 主 曰 返 吃(固然)。'],
  ['erased Prop 固 passed to untyped fn param', '入口 主。函 吃(甲) 曰 返 42。函 主 曰 返 吃(固)。'],
  ['erased Sort 命 passed to untyped fn param', '入口 主。函 吃(甲) 曰 返 42。函 主 曰 返 吃(命)。'],
  ['erased proof 固然 passed to untyped ADT ctor field', '入口 主。型 偶 曰 与(甲、乙)。函 主 曰 令 对 曰 与(固然、一)、返 配 对 曰 与(甲、乙) 则 加(乙、零) 止。'],
  ['erased Prop 固 passed to untyped ADT ctor field', '入口 主。型 偶 曰 与(甲、乙)。函 主 曰 令 对 曰 与(固、一)、返 配 对 曰 与(甲、乙) 则 加(乙、零) 止。'],
  ['erased proof 固然 passed to untyped lambda param', '入口 主。函 主 曰 返 (函(甲) 曰 42)(固然)。'],
  ['match Auto arm1 + I64 arm2 + Bytes arm3 mismatch', '入口 主。型 三态 曰 甲(值)、乙、丙。函 测(态) 曰 返 配 态 曰 甲(值) 则 值、乙 则 一、丙 则 「文」 止。函 主 曰 返 测(乙)。'],
  ['mismatched dependent proof 悖 vs 固然', '入口 主。函 留(命甲 为 命、值、证 为 命甲) 曰 返 值。函 主 曰 返 加(留(悖、42、固然)、零)。'],
  ['erased proof used in arithmetic', '入口 主。函 取(证 为 固) 曰 返 加(证、一)。函 主 曰 返 取(固然)。'],
  ['shadowed local Prop 固 = 悖 vs 固然 (from_let)', '入口 主。函 留(命甲 为 命、值、证 为 命甲) 曰 返 值。函 主 曰 令 固 为 命 曰 悖、返 加(留(固、42、固然)、零)。'],
  ['shadowed param Prop 固 vs 固然', '入口 主。函 留(命甲 为 命、值、证 为 命甲) 曰 返 值。函 攻(固 为 命、证 为 固) 曰 返 留(固、42、证)。函 主 曰 返 加(攻(悖、固然)、零)。'],
  ['let re-shadowing Prop parameter', '入口 主。函 留(命甲 为 命、值、证 为 命甲) 曰 返 值。函 攻(命甲 为 命、证 为 命甲) 曰 令 命甲 为 命 曰 悖、返 留(命甲、42、证)。函 主 曰 返 加(攻(固、固然)、零)。'],
  ['shadowed local True = False vs proof (ASCII)', 'fn keep(P:Prop,x:i64,h:P) -> i64 {return x;} fn main() -> i64 {let True:Prop = False; return keep(True,42,proof);}'],
]) {
  for (const [mod, tag] of [[rustMod, 'Stage0'], [stage2Mod, 'Stage2']]) {
    const res = json(mod, 1, invalid);
    assert.equal(res.error?.code, 'E-TYPE:MISMATCH', `${tag} must reject with E-TYPE:MISMATCH: ${label} (got ${JSON.stringify(res)})`);
  }
}
console.log('PASS WEN5-9: All 13 erasure-boundary, Auto-match & dependent-Prop soundness checks (E-TYPE:MISMATCH parity)');

// 10. Negative controls: removed pseudo-classical names, reserved prim redefs, syntax errors & Stage 2 bounds
for (const [label, invalid] of [
  // Removed compound / colliding / hardware-in-hanfu primitives
  ['removed primitive 不大于', '入口 主。函 主 曰 返 不大于(3、4)。'],
  ['removed primitive 余', '入口 主。函 主 曰 返 余(17、5)。'],
  ['removed primitive 升', '入口 主。函 主 曰 返 升(42)。'],
  ['removed primitive 异或', '入口 主。函 主 曰 返 异或(13、7)。'],
  ['removed primitive 左移', '入口 主。函 主 曰 返 左移(一、2)。'],
  ['removed primitive 右移', '入口 主。函 主 曰 返 右移(8、一)。'],
  ['removed primitive 小加', '入口 主。函 主 曰 返 小加(一、2)。'],
  ['removed primitive 小异或', '入口 主。函 主 曰 返 小异或(5、3)。'],
  ['removed primitive 字节置四', '入口 主。函 主 曰 返 bytes.len(字节置四(bytes.alloc(6)、一、42))。'],
  ['removed primitive 字节取区', '入口 主。函 主(操、址、长) 曰 返 字节取区(址、长)。'],
  ['removed primitive 列推', '入口 主。函 主 曰 返 vec.len(列推(vec.new(4)、一))。'],
  ['removed primitive 列建', '入口 主。函 主 曰 返 vec.len(列建(4))。'],
  // Removed C-style machine-width Chinese base types
  ['removed type 整 (return annotation)', '入口 主。函 主 为 整 曰 返 42。'],
  ['removed type 整 (param annotation)', '入口 主。函 吃(甲 为 整) 曰 返 加(甲、一)。函 主 曰 返 吃(41)。'],
  ['removed type 整 (type value)', '入口 主。函 主 曰 返 整。'],
  ['removed type 小整', '入口 主。函 吃(甲 为 小整) 曰 返 加(甲、一)。函 主 曰 返 吃(41)。'],
  ['removed type 列', '入口 主。函 吃(甲 为 列) 曰 返 vec.len(甲)。函 主 曰 返 吃(vec.new(4))。'],
  ['removed type 闭函', '入口 主。函 吃(甲 为 闭函) 曰 返 甲(一)。函 主 曰 返 加(吃(函(乙) 曰 加(乙、一))、零)。'],
  // Reserved Map-native single-char primitives cannot be shadowed by top-level fn/ctor
  ['reserved primitive fn 不', '入口 主。函 不(甲) 曰 返 甲。函 主 曰 返 一。'],
  ['reserved primitive ctor 大', '入口 主。型 象 曰 大(甲、乙)。函 主 曰 返 一。'],
  ['reserved primitive fn 且', '入口 主。函 且(甲、乙) 曰 返 甲。函 主 曰 返 一。'],
  ['reserved primitive ctor 并', '入口 主。型 象 曰 并(甲、乙)。函 主 曰 返 一。'],
  ['reserved primitive ctor 或', '入口 主。型 象 曰 或(甲、乙)。函 主 曰 返 一。'],
  ['reserved primitive ctor 加', '入口 主。型 象 曰 加(甲、乙)。函 主 曰 返 一。'],
  // Classical syntax & structural negative parity
  ['missing top-level 。 on 函', '入口 主。函 主 曰 返 1'],
  ['missing top-level 。 on 型', '型 色 曰 红、蓝'],
  ['empty 函 body before 。', '入口 主。函 主 曰 。'],
  ['trailing 、 in 型 曰 ... 。', '型 色 曰 红、。入口 主。函 主 曰 返 1。'],
  ['missing 止 on 配', '型 色 曰 甲。入口 主。函 主 曰 返 配 甲 曰 甲 则 1。'],
  ['empty 配 arms', '型 色 曰 甲。入口 主。函 主 曰 返 配 甲 曰 止。'],
  ['trailing 、 before 止', '型 色 曰 甲。入口 主。函 主 曰 返 配 甲 曰 甲 则 1、止。'],
  ['unclosed 「 string', '入口 主。函 主 曰 返 「未闭。'],
  ['duplicate builtin family 然否', '型 然否 曰 空。入口 主。函 主 曰 返 1。'],
  ['duplicate builtin family 命', '型 命 曰 空。入口 主。函 主 曰 返 1。'],
  ['invalid integer suffix 12甲', '入口 主。函 主 曰 返 12甲。'],
  ['broken fullwidth delimiter', '入口 主。函 主 曰 返 加（1、2。'],
  ['bare non-nullary ctor shadowing 零', '型 象 曰 零(值)、然(值)。入口 主。函 主 曰 返 加(零、一)。'],
  ['bare non-nullary ctor shadowing 固然', '型 象 曰 固然(值)。入口 主。函 留(命甲 为 命、证 为 命甲) 曰 返 一。函 主 曰 返 留(固、固然)。'],
  ['parenthesized trailing 、', '入口 主。函 主 曰 返 (42、)。'],
  ['返 followed by 令', '入口 主。函 主 曰 返 令 甲 曰 1、甲。'],
  ['missing 。 after 入口', '入口 主 函 主 曰 返 42。'],
  ['numeric inductive family 123', '型 123 曰 甲。入口 主。函 主 曰 返 1。'],
  ['float binder name 1.25', '入口 主。函 主 曰 令 1.25 曰 42、返 1。'],
  ['let inside call argument', 'fn main() -> i64 { return add(let x = 42; x, 0); }'],
  ['let inside unparenthesized let RHS', '入口 主。函 主 曰 令 甲 曰 令 乙 曰 42; 乙、返 甲。'],
]) {
  for (const [mod, tag] of [[rustMod, 'Stage0'], [stage2Mod, 'Stage2']]) {
    const res = json(mod, 1, invalid);
    assert.ok(res.error?.code, `${tag} must reject: ${label} (got ok)`);
  }
}

for (const [input, code] of [
  [`入口 主。函 主 曰 返 ${'（'.repeat(3000)}0${'）'.repeat(3000)}。`, 'E-LIMIT:DELIMITER-DEPTH'],
  [`入口 主。函 主 曰 ${'令 甲 曰 0、'.repeat(2000)}返 1。`, 'E-LIMIT:PARSE-DEPTH'],
  [Uint8Array.of(0xc0, 0xaf), 'E-ENCODING'],
]) {
  assert.equal(json(stage2Mod, 1, input).error?.code, code, `Stage2 bound ${code}`);
}
console.log('PASS WEN5-10: All 45 removed-name/reserved/syntax negative parity controls & Stage 2 classical depth bounds');

// 11. Verifier #20 adversarial soundness & Stage 0 <-> Stage 2 parity regressions (#20.1-#20.7)
// #20.1: rebind_from_right & lam(P:Prop) outer-capture anti-forgery (MUST reject in BOTH Stage 0 & Stage 2)
for (const [label, invalid] of [
  [
    '#20.1a if-branch rebind_from_right variable capture False forgery',
    'fn main() -> False { let f = if(0, lam(P: Prop, p: P, x) { return x; }, lam(Q: Prop, q: Q, x) { return lam(P: Prop, y: i64) { return q; }; }); let g = f(True, proof, 0); return g(False, 0); }',
  ],
  [
    '#20.1b match-branch rebind_from_right variable capture False forgery',
    'inductive Bit { Zero; One; } fn main() -> False { let f = match Zero { Zero => lam(P: Prop, p: P, x) { return x; }; One => lam(Q: Prop, q: Q, x) { return lam(P: Prop, y: i64) { return q; }; }; }; let g = f(True, proof, 0); return g(False, 0); }',
  ],
  [
    '#20.1c inner lam(P:Prop) shadowing captured outer h:P False forgery',
    'fn forge(P: Prop, h: P) -> False { let k = lam(P: Prop, x: i64) { return h; }; return k(False, 0); } fn main() -> False { return forge(True, proof); }',
  ],
]) {
  for (const [mod, tag] of [[rustMod, 'Stage0'], [stage2Mod, 'Stage2']]) {
    const res = json(mod, 1, invalid);
    assert.ok(res.error?.code, `${tag} must reject ${label} (got ${JSON.stringify(res)})`);
  }
}

// #20.2: Untyped HOF Auto/"" callee erasure soundness (MUST reject E-TYPE:MISMATCH in BOTH Stage 0 & Stage 2)
for (const [label, invalid] of [
  [
    '#20.2a untyped HOF callee passing erased 固然',
    '入口 主。函 施(函甲) 曰 返 函甲(固然)。函 取(甲) 曰 返 加(甲、一)。函 主 曰 返 加(施(取)、零)。',
  ],
  [
    '#20.2b untyped HOF callee passing erased 固然 before computational arg (no arg shifting)',
    '入口 主。函 施(函甲) 曰 返 函甲(固然、41)。函 差(甲、乙) 曰 返 减(乙、甲)。函 主 曰 返 加(施(差)、零)。',
  ],
  [
    '#20.2c untyped HOF callee passing erased Prop 固',
    '入口 主。函 施(函甲) 曰 返 函甲(固)。函 取(甲) 曰 返 加(甲、一)。函 主 曰 返 加(施(取)、零)。',
  ],
]) {
  for (const [mod, tag] of [[rustMod, 'Stage0'], [stage2Mod, 'Stage2']]) {
    const res = json(mod, 1, invalid);
    assert.equal(res.error?.code, 'E-TYPE:MISMATCH', `${tag} must reject with E-TYPE:MISMATCH: ${label} (got ${JSON.stringify(res)})`);
  }
}

// #20.3a: Dependent Prop alpha-equivalent closure branch join (MUST accept in BOTH Stage 0 & Stage 2)
{
  const alphaCanon = '入口 主。函 主 曰 令 施 曰 若(一、函(命甲 为 命、证 为 命甲、值) 曰 值、函(命乙 为 命、据 为 命乙、乙) 曰 加(10、乙))、返 施(固、固然、32)。';
  const { a, b } = parity('#20.3a classical dependent Prop alpha-equiv branch join (true arm)', alphaCanon, integer(32));
  assert.equal(run(a.mod), 32n);
  assert.equal(run(b.mod), 32n);
}
parity(
  '#20.3a classical dependent Prop alpha-equiv branch join (false arm)',
  '入口 主。函 主 曰 令 施 曰 若(零、函(命甲 为 命、证 为 命甲、值) 曰 值、函(命乙 为 命、据 为 命乙、乙) 曰 加(10、乙))、返 施(固、固然、32)。',
  integer(42),
);
parity(
  '#20.3a ASCII dependent Prop alpha-equiv branch join',
  'fn main() { let f = if(1, lam(P: Prop, h: P) { return h; }, lam(Q: Prop, k: Q) { return k; }); return 0; }',
  integer(0),
);

// #20.3b: Nested mismatched closure branch joins (MUST reject in BOTH Stage 0 & Stage 2)
for (const [label, invalid] of [
  [
    '#20.3b classical nested closure param relevance mismatch (乙 vs 乙 为 固)',
    '入口 主。函 主 曰 令 施 曰 若(一、函(甲) 曰 函(乙) 曰 加(甲、乙)、函(甲) 曰 函(乙 为 固) 曰 甲)、返 加(施(一)(固然)、零)。',
  ],
  [
    '#20.3b ASCII nested closure param type mismatch (i64 vs Bytes)',
    'fn main() { let f = if(1, lam() { return lam(x: i64) { return 1; }; }, lam() { return lam(y: Bytes) { return 1; }; }); return 0; }',
  ],
]) {
  for (const [mod, tag] of [[rustMod, 'Stage0'], [stage2Mod, 'Stage2']]) {
    const res = json(mod, 1, invalid);
    assert.ok(res.error?.code, `${tag} must reject ${label} (got ${JSON.stringify(res)})`);
  }
}

// #20.4: Omitted dependent proof return instantiation (MUST accept in BOTH Stage 0 & Stage 2, reject wrong proof target)
parity(
  '#20.4a classical omitted dependent proof return instantiation',
  '入口 主。函 恒证(命甲 为 命、证 为 命甲) 曰 返 证。函 主 为 固 曰 返 恒证(固、固然)。',
  integer(0),
);
parity(
  '#20.4b ASCII omitted dependent proof return instantiation',
  'fn id_p(P: Prop, h: P) { return h; } fn main() -> True { return id_p(True, proof); }',
  integer(0),
);
parity(
  '#20.4c omitted dependent proof return consumed by dependent proof boundary',
  '入口 主。函 恒证(命甲 为 命、证 为 命甲) 曰 返 证。函 留(命甲 为 命、值、证 为 命甲) 曰 返 值。函 主 曰 返 加(留(固、42、恒证(固、固然))、零)。',
  integer(42),
);
for (const [mod, tag] of [[rustMod, 'Stage0'], [stage2Mod, 'Stage2']]) {
  const res = json(mod, 1, '入口 主。函 恒证(命甲 为 命、证 为 命甲) 曰 返 证。函 主 为 悖 曰 返 恒证(固、固然)。');
  assert.equal(res.error?.code, 'E-TYPE:MISMATCH', `${tag} must reject mismatched instantiated proof return True vs False`);
}

// #20.5: Untyped 3-arg buffer-ABI entry defaults to scalar i64 (accepts 返 操, rejects bytes.len(操))
parity(
  '#20.5a untyped 3-arg entry returning op directly',
  '入口 主。函 主(操、址、长) 曰 返 操。',
  [
    [7, '', scalar(7)],
    [42, 'abc', scalar(42)],
  ],
);
for (const [mod, tag] of [[rustMod, 'Stage0'], [stage2Mod, 'Stage2']]) {
  const res = json(mod, 1, '入口 主。函 主(操、址、长) 曰 返 bytes.len(操)。');
  assert.equal(res.error?.code, 'E-TYPE:MISMATCH', `${tag} must reject bytes.len(操) on untyped 3-arg entry (got ${JSON.stringify(res)})`);
}

// #20.6: promote typed WASM substrate parity (MUST reject untyped ADT fields & untyped params in BOTH stages)
for (const [label, invalid] of [
  [
    '#20.6a promote on ADT with untyped fields 与(1、2)',
    '入口 主。型 偶 曰 与(甲、乙)。函 主 曰 令 项 曰 promote(与(1、2))、返 配 项 曰 与(甲、乙) 则 加(甲、乙) 止。',
  ],
  [
    '#20.6b promote on untyped parameter 值',
    '入口 主。函 升试(值) 曰 返 promote(值)。函 主 曰 返 加(升试(42)、零)。',
  ],
]) {
  for (const [mod, tag] of [[rustMod, 'Stage0'], [stage2Mod, 'Stage2']]) {
    const res = json(mod, 1, invalid);
    assert.equal(res.error?.code, 'E-TYPE:MISMATCH', `${tag} must reject with E-TYPE:MISMATCH: ${label} (got ${JSON.stringify(res)})`);
  }
}

// #20.7: Unsigned i64.lt_u WASM parity on 大(-1, 1) == 1n
{
  const { a, b } = parity('#20.7 unsigned 大(-1, 1) == 1n WASM parity', '入口 主。函 主 曰 返 大(-1、一)。', integer(1));
  assert.equal(run(a.mod), 1n, 'Stage0 大(-1, 1) === 1n');
  assert.equal(run(b.mod), 1n, 'Stage2 大(-1, 1) === 1n');
}
console.log('PASS WEN5-11: All Verifier #20 regressions (#20.1-#20.7: anti-forgery, HOF erasure, Prop alpha-equiv, nested closures, omitted proof ret, untyped 3-arg entry, promote typing, unsigned 大)');

// 12. Verifier #32 Round 2 adversarial soundness & parity regressions (#32.1a-#32.3)
// #32.1a: Ty::instantiate_proof variable-capture anti-forgery (MUST reject in BOTH Stage 0 & Stage 2)
for (const [label, invalid] of [
  [
    '#32.1a top-level make instantiate_proof variable capture False forgery',
    'fn make(Q: Prop, q: Q) { return lam(P: Prop, x: i64) { return q; }; } fn attack(P: Prop, h: P) -> False { let k = make(P, h); return k(False, 0); } fn main() -> False { return attack(True, proof); }',
  ],
  [
    '#32.1a local let make instantiate_proof variable capture False forgery',
    'fn attack(P: Prop, h: P) -> False { let make = lam(Q: Prop, q: Q) { return lam(P: Prop, x: i64) { return q; }; }; let k = make(P, h); return k(False, 0); } fn main() -> False { return attack(True, proof); }',
  ],
]) {
  for (const [mod, tag] of [[rustMod, 'Stage0'], [stage2Mod, 'Stage2']]) {
    const res = json(mod, 1, invalid);
    assert.ok(res.error?.code, `${tag} must reject ${label} (got ${JSON.stringify(res)})`);
  }
}

// #32.1b: Bound True:Prop vs concrete True namespace separation (ALL 3 MUST reject E-TYPE:MISMATCH in BOTH stages)
for (const [label, invalid] of [
  [
    '#32.1b-1 lam(True: Prop) returning concrete proof must not forge False',
    'fn main() -> False { let k = lam(True: Prop, x: i64) { return proof; }; return k(False, 0); }',
  ],
  [
    '#32.1b-2 fn f(True: Prop) returning concrete proof must not forge False',
    'fn f(True: Prop, x: i64) { return proof; } fn main() -> False { return f(False, 0); }',
  ],
  [
    '#32.1b-3 make(Q: Prop, q: Q) returning lam(True: Prop) must not capture concrete True',
    'fn make(Q: Prop, q: Q) { return lam(True: Prop, x: i64) { return q; }; } fn main() -> False { return make(True, proof)(False, 0); }',
  ],
]) {
  for (const [mod, tag] of [[rustMod, 'Stage0'], [stage2Mod, 'Stage2']]) {
    const res = json(mod, 1, invalid);
    assert.equal(res.error?.code, 'E-TYPE:MISMATCH', `${tag} must reject with E-TYPE:MISMATCH: ${label} (got ${JSON.stringify(res)})`);
  }
}

// #32.1c: Non-Prop param P: i64 does NOT shadow outer P: Prop (BOTH MUST accept & return 0n in BOTH stages)
for (const [label, prog] of [
  [
    '#32.1c-1 non-Prop inner lam(P: i64) preserves outer P: Prop',
    'fn make(P: Prop, h: P) { return lam(P: i64) { return h; }; } fn main() -> True { return make(True, proof)(0); }',
  ],
  [
    '#32.1c-2 if-branch rebind with non-Prop inner lam(P: i64)',
    'fn main() -> True { let f = if(0, lam(P: Prop, p: P, x) { return x; }, lam(Q: Prop, q: Q, x) { return lam(P: i64) { return q; }; }); return f(True, proof, 0)(0); }',
  ],
]) {
  const { a, b } = parity(label, prog, integer(0));
  assert.equal(run(a.mod), 0n, `Stage0 ${label} === 0n`);
  assert.equal(run(b.mod), 0n, `Stage2 ${label} === 0n`);
}

// #32.2: fn cast(f) -> Closure { return f; } must NOT bypass untyped HOF erasure guard (E-TYPE:MISMATCH in BOTH stages)
for (const [label, invalid] of [
  [
    '#32.2a cast(take)(proof) untyped HOF erasure guard',
    'fn cast(f) -> Closure { return f; } fn take(x) { return add(x, 1); } fn main() { return add(cast(take)(proof), 0); }',
  ],
  [
    '#32.2b cast(sub2)(proof, 41) untyped HOF no-arg-shift erasure guard',
    'fn cast(f) -> Closure { return f; } fn sub2(a, b) { return sub(b, a); } fn main() { return add(cast(sub2)(proof, 41), 0); }',
  ],
]) {
  for (const [mod, tag] of [[rustMod, 'Stage0'], [stage2Mod, 'Stage2']]) {
    const res = json(mod, 1, invalid);
    assert.equal(res.error?.code, 'E-TYPE:MISMATCH', `${tag} must reject with E-TYPE:MISMATCH: ${label} (got ${JSON.stringify(res)})`);
  }
}

// #32.3: Recursive explicit -> Closure convergence (direct & mutual) + depth-5 erasure soundness
for (const [label, prog] of [
  [
    '#32.3a direct recursive -> Closure converges',
    'fn f(n: i64) -> Closure { return lam(x: i64) { return f(n); }; } fn main() -> i64 { return 0; }',
  ],
  [
    '#32.3b mutually recursive -> Closure converges',
    'fn f(n) -> Closure { return lam(x) { return g(n); }; } fn g(n) -> Closure { return lam(x) { return f(n); }; } fn main() { return 0; }',
  ],
]) {
  const { a, b } = parity(label, prog, integer(0));
  assert.equal(run(a.mod), 0n, `Stage0 ${label} === 0n`);
  assert.equal(run(b.mod), 0n, `Stage2 ${label} === 0n`);
}
for (const [mod, tag] of [[rustMod, 'Stage0'], [stage2Mod, 'Stage2']]) {
  const res = json(
    mod,
    1,
    'fn rec(n) -> Closure { return lam(x) { return rec(n); }; } fn main() { return add(rec(0)(0)(0)(0)(0)(0)(proof), 0); }',
  );
  assert.equal(res.error?.code, 'E-TYPE:MISMATCH', `${tag} must reject depth-5 recursive -> Closure erased proof with E-TYPE:MISMATCH (got ${JSON.stringify(res)})`);
}
console.log('PASS WEN5-12: All Verifier #32 Round 2 regressions (#32.1a-#32.3: instantiate_proof capture, True:Prop separation, non-Prop P:i64, cast(f)->Closure HOF guard, recursive -> Closure convergence & depth-5 erasure)');
