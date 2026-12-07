import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { bundle } from '../wen-compiler/bundle.mjs';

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
const stage2Mod = new WebAssembly.Module(stage2Bytes);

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

function assertPureClassicalExec(label, source) {
  for (const forbidden of [
    '{', '}', ';', ':', '->',
    'i64', 'i32', 'Bytes', 'Vec', 'Bool', 'Closure', 'Prop', 'True', 'False',
    'fn ', 'let ', 'match ', 'if(', 'return ', 'lam(',
  ]) {
    assert.ok(!source.includes(forbidden), `${label} must not contain ${JSON.stringify(forbidden)}`);
  }
}

// 1. Canonical pure classical executable examples: byte emitter + ADT/closure/taint
const canonByteEmitter = readFileSync(new URL('01_classical_byte_emitter.wen', canonDir), 'utf8');
assertPureClassicalExec('01_classical_byte_emitter.wen', canonByteEmitter);
{
  const s0 = compile(rustMod, canonByteEmitter, 'Stage0 canon byte-emitter');
  const s2 = compile(stage2Mod, canonByteEmitter, 'Stage2 canon byte-emitter');
  for (const digit of ['0', '3', '8', '9']) {
    const b0 = invoke(s0.mod, 1, digit);
    const b2 = invoke(s2.mod, 1, digit);
    assert.deepEqual(b2, b0, `byte-emitter parity for digit ${digit}`);
    assert.ok(WebAssembly.validate(b2));
    const gen = new WebAssembly.Module(b2);
    assert.deepEqual(WebAssembly.Module.imports(gen), []);
    assert.equal(run(gen), BigInt(digit));
  }
  console.log('PASS WEN4b-1: Pure classical byte emitter parity (digits 0, 3, 8, 9)');
}

const canonTotal = readFileSync(new URL('02_classical_adt_closure_taint.wen', canonDir), 'utf8');
assertPureClassicalExec('02_classical_adt_closure_taint.wen', canonTotal);
parity('02_classical_adt_closure_taint.wen', canonTotal, integer(42));
for (const [mod, op, tag] of [[rustMod, 3, 'Stage0'], [stage2Mod, 2, 'Stage2']]) {
  const audit = json(mod, op, canonTotal);
  const entry = audit.functions.find((f) => f.name === audit.entry);
  assert.ok(entry, `${tag} audit entry`);
  assert.deepEqual(entry.anf_eff, { stratum: 'S2', offers: [15], eff_vars: [] }, `${tag} ANF effect parity`);
}
console.log('PASS WEN4b-2: Pure classical ADT/mutual-tail-rec/closure/promote/dependent-proof ANF parity');

// 2. Fullwidth punctuation + ideographic space + 「...」 classical string literals + Bytes/Vec ops
parity('fullwidth punctuation, 「...」 strings and classical Bytes/Vec ops', `
入口 主。
函 主（令码 为 小整、址 为 小整、长 为 小整） 为 字节 曰
  令 入文 曰 字节取区（址、长）、
  令 改文 曰 字节置（入文、零、令码）、
  令 表 曰 列建（8）、
  令 推后 曰 列推（列推（表、字节长（入文））、42）、
  令 示 曰 字节置四（字节建（6）、1、4294967552）、
  令 同否 曰 字节同（字节切（入文、零、1）、字节切（入文、零、1））、
  令 变 曰 字节变长（128）、
  令 终值 曰 加（字节取四（示、1）、加（列长（推后）、加（同否、字节长（变））））、
  令 首字节 曰 若（同（终值、261）、字节切（改文、零、2）、字节切（改文、零、1））、
  返 字节接（首字节、「见道　文」）。
`, [
  [65, 'xy', Buffer.from('Ay见道　文')],
  [90, 'qr', Buffer.from('Zr见道　文')],
]);
console.log('PASS WEN4b-3: Fullwidth punctuation + 「...」 classical strings + Bytes/Vec primitives');

// 3. Nested 配…曰…则…止, inside 令, inside 加(...), postfix calls, lambdas, parenthesized block, zero-arg forms
parity('nested 配, postfix call, classical lambda, zero-arg & 至 arrow', `
入口 主。
型 色 曰 红、蓝(量 为 整)。
型 盒 曰 空、装(内 为 色)。
函 取加(甲 为 整) 为 闭函 曰 返 函(乙 为 整) 曰 加(甲、乙)。
函 常值 至 整 曰 返 5。
函 无饰 曰 返 2。
函 零参() 为 整 曰 返 3。
函 主 为 整 曰
  令 一 曰 (令 甲 曰 常值()、返 加(甲、加(无饰()、零参())))、
  令 盒值 曰 装(蓝(10))、
  令 嵌套 曰 配 盒值 曰
    空 则 零、
    装(色值) 则 配 色值 曰 红 则 1、蓝(量) 则 加(量、配 蓝(2) 曰 红 则 0、蓝(次) 则 次 止) 止
  止、
  令 闭值 曰 (配 盒值 曰 空 则 函(值 为 整) => 值、装(实) 则 函(乙 为 整) 曰 加(10、乙) 止)(5)、
  令 后调 曰 配 空 曰 空 则 函(乙 为 整) 曰 加(4、乙)、装(实) 则 函(乙 为 整) 曰 乙 止(1)、
  返 加(一、加(嵌套、加(闭值、后调)))。
`, integer(42));
console.log('PASS WEN4b-4: Nested 配, parenthesized 令 block, postfix calls, classical lambdas & zero-arg syntax');

// 4. All 10 Chinese base types + 固然/零/然/否 + wrapping i32 + bitwise + comparisons + div/rem
parity('all 10 Chinese base types, literals, bitwise & wrapping i32 ops', `
入口 主。
函 用闭(关 为 闭函、值 为 整) 为 整 曰 返 关(值)。
函 判型(命甲 为 命、证 为 命甲、型乙 为 型、固丙 为 固) 为 整 曰 返 4。
函 备悖(假 为 悖) 为 整 曰 返 42。
函 主 为 整 曰
  令 甲 为 整 曰 13、
  令 乙 为 小整 曰 7、
  令 判 为 然否 曰 同(甲、13)、
  令 证固 为 固 曰 固然、
  令 异值 为 整 曰 异或(甲、乙)、
  令 移值 为 整 曰 且(或(4、2)、左移(右移(8、1)、1))、
  令 算值 为 整 曰 除(21、3)、
  令 余值 为 整 曰 余(17、5)、
  令 绕值 为 整 曰 小加(小减(小乘(4294967295、2)、小除(8、2))、小余(7、4))、
  令 小位 为 整 曰 小且(小或(小异或(5、3)、小左移(小右移(4、1)、1))、6)、
  令 比值 为 整 曰 加(加(同(异值、10)、小(3、4))、加(不大于(4、4)、加(小同(2、2)、小小(1、2))))、
  令 列值 为 列 曰 列推(列建(4)、1)、
  令 稳 为 整 曰 加(移值、加(算值、加(余值、加(小位、减(绕值、绕值)))))、
  返 加(加(用闭(函(丙 为 整) 曰 加(丙、比值)、15)、加(列长(列值)、判))、加(加(稳、判型(固、固然、整、证固))、加(否、加(然、加(零、减(然、1))))))。
`, integer(42));
console.log('PASS WEN4b-5: All 10 Chinese base types, 固然/零/然/否, bitwise, comparison & wrapping i32 parity');

// 5. K-ATK-15 source mutation verified on pure classical 异或 program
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
  const xorProg = '入口 主。函 主 为 整 曰 返 异或(13、7)。';
  assertPureClassicalExec('K-ATK-15 classical xor', xorProg);
  assert.equal(run(compile(stage2Mod, xorProg, 'baseline xor').mod), 10n);
  assert.equal(run(compile(s2Mut, xorProg, 'mutated xor').mod), 15n);
  console.log('PASS WEN4b-6: K-ATK-15 classical 异或(13、7) mutation 10 -> 15');
}

// 6. Compound identifiers containing keyword characters never split + shadowing of 零/然/否/加 by locals & ctors
parity('compound identifiers无为/法则/止步/自至/子曰', `
入口 主。
函 无为(法则 为 整) 为 整 曰
  令 止步 曰 加(法则、1)、
  令 自至 曰 加(止步、2)、
  返 加(自至、10)。
函 子曰 为 整 曰 返 29。
函 主 为 整 曰 返 加(无为(零)、子曰())。
`, integer(42));

parity('local variable and ADT constructor shadowing of 零/然/否/加', `
入口 主。
型 象 曰 零、然(实 为 整)、加(左 为 整、右 为 整)。
函 整加(甲 为 整、乙 为 整) 为 整 曰 返 sub(甲、sub(0、乙))。
函 主 为 整 曰
  令 否 曰 40、
  令 初 曰 然(否)、
  返 配 初 曰
    零 则 0、
    然(实) 则 配 加(实、2) 曰 零 则 0、然(内) 则 内、加(甲、乙) 则 整加(甲、乙) 止、
    加(甲、乙) 则 1
  止。
`, integer(42));

parity('local closure shadowing primitive 加', `
入口 主。
函 主 为 整 曰
  令 加 曰 函(甲 为 整、乙 为 整) 曰 整加值(甲、乙)、
  返 加(40、2)。
函 整加值(甲 为 整、乙 为 整) 为 整 曰 返 加(甲、乙)。
`, integer(42));
console.log('PASS WEN4b-7: Compound identifier non-splitting and clean 零/然/否/加 shadowing parity');

// 7. Stage 0 classical 数 / 限数 BigNat + 别名 / 命题 / 内存
{
  const natProg = `
入口 主。
内存 16。
别名 实整 曰 整。
命题 恒真。
函 主 为 数 曰
  令 丙 为 限数 曰 限数(2、5)、
  令 大数 为 数 曰 数加(100000000000000000000、数乘(数自整(20)、数继(零)))、
  令 同否 为 实整 曰 数同(大数、100000000000000000020)、
  令 变小 为 实整 曰 数小(数前(丙)、数自文(「9」))、
  返 若(且(同否、变小)、数加(大数、限值(数前(丙)))、数自整(零))。
`;
  const compiled = compile(rustMod, natProg, 'Stage0 classical Nat/Fin');
  const out = utf8.decode(invoke(compiled.mod, 0, ''));
  assert.equal(out, '100000000000000000021', 'Stage0 classical Nat exact decimal');
  console.log('PASS WEN4b-8: Stage 0 classical 数/限数/限值/别名/命题/内存 accepted and executed');
}

// 8. Negative parity checks (rejected by BOTH Stage 0 and Stage 2)
for (const [label, invalid] of [
  ['missing top-level 。 on 函', '入口 主。函 主 为 整 曰 返 1'],
  ['missing top-level 。 on 型', '型 色 曰 红、蓝'],
  ['empty 函 body before 。', '入口 主。函 主 为 整 曰 。'],
  ['trailing 、 in 型 曰 ... 。', '型 色 曰 红、。入口 主。函 主 为 整 曰 返 1。'],
  ['missing 止 on 配', '型 色 曰 甲。入口 主。函 主 为 整 曰 返 配 甲 曰 甲 则 1。'],
  ['empty 配 arms', '型 色 曰 甲。入口 主。函 主 为 整 曰 返 配 甲 曰 止。'],
  ['trailing 、 before 止', '型 色 曰 甲。入口 主。函 主 为 整 曰 返 配 甲 曰 甲 则 1、止。'],
  ['unclosed 「 string', '入口 主。函 主 为 字节 曰 返 「未闭。'],
  ['duplicate builtin family 整', '型 整 曰 空。入口 主。函 主 为 整 曰 返 1。'],
  ['duplicate builtin family 然否', '型 然否 曰 空。入口 主。函 主 为 整 曰 返 1。'],
  ['mismatched dependent proof 悖 vs 固然', '入口 主。函 留(命甲 为 命、值 为 整、证 为 命甲) 为 整 曰 返 值。函 主 为 整 曰 返 留(悖、42、固然)。'],
  ['erased proof used as int', '入口 主。函 取(证 为 固) 为 整 曰 返 加(证、1)。函 主 为 整 曰 返 取(固然)。'],
  ['invalid integer suffix 12甲', '入口 主。函 主 为 整 曰 返 12甲。'],
  ['broken fullwidth delimiter', '入口 主。函 主 为 整 曰 返 加（1、2。'],
  ['shadowed local Prop 固 = 悖 vs 固然', '入口 主。函 留(命甲 为 命、值 为 整、证 为 命甲) 为 整 曰 返 值。函 主 为 整 曰 令 固 为 命 曰 悖、返 留(固、42、固然)。'],
  ['shadowed param Prop 固 vs 固然', '入口 主。函 留(命甲 为 命、值 为 整、证 为 命甲) 为 整 曰 返 值。函 攻(固 为 命、证 为 固) 为 整 曰 返 留(固、42、证)。函 主 为 整 曰 返 攻(悖、固然)。'],
  ['shadowed local True = False vs proof', 'fn keep(P:Prop,x:i64,h:P) -> i64 {return x;} fn main() -> i64 {let True:Prop = False; return keep(True,42,proof);}'],
  ['bare non-nullary ctor shadowing 零', '型 象 曰 零(值 为 整)、然(值 为 整)。入口 主。函 主 为 整 曰 返 加(零、1)。'],
  ['bare non-nullary ctor shadowing 固然', '型 象 曰 固然(值 为 整)。入口 主。函 留(命甲 为 命、证 为 命甲) 为 整 曰 返 1。函 主 为 整 曰 返 留(固、固然)。'],
  ['parenthesized trailing 、', '入口 主。函 主 为 整 曰 返 (42、)。'],
  ['返 followed by 令', '入口 主。函 主 为 整 曰 返 令 甲 曰 1、甲。'],
  ['missing 。 after 入口', '入口 主 函 主 为 整 曰 返 42。'],
  ['numeric inductive family 123', '型 123 曰 甲。入口 主。函 主 为 整 曰 返 1。'],
  ['float binder name 1.25', '入口 主。函 主 为 整 曰 令 1.25 曰 42、返 1。'],
  ['let re-shadowing Prop parameter', '入口 主。函 留(命甲 为 命、值 为 整、证 为 命甲) 为 整 曰 返 值。函 攻(命甲 为 命、证 为 命甲) 为 整 曰 令 命甲 为 命 曰 悖、返 留(命甲、42、证)。函 主 为 整 曰 返 攻(固、固然)。'],
  ['let inside call argument', 'fn main() -> i64 { return add(let x = 42; x, 0); }'],
  ['let inside unparenthesized let RHS', '入口 主。函 主 为 整 曰 令 甲 曰 令 乙 曰 42; 乙、返 甲。'],
]) {
  for (const [mod, tag] of [[rustMod, 'Stage0'], [stage2Mod, 'Stage2']]) {
    const res = json(mod, 1, invalid);
    assert.ok(res.error?.code, `${tag} must reject: ${label} (got ok)`);
  }
}

for (const [label, invalidStage0, expectedCode] of [
  ['alias overriding 固', '别名 固 曰 整。入口 主。函 主 为 整 曰 返 1。', 'E-NAME:DUPLICATE'],
  ['alias overriding True', 'alias True = i64; fn main() -> i64 { return 1; }', 'E-NAME:DUPLICATE'],
  ['prop overriding 命', '命题 命。入口 主。函 主 为 整 曰 返 1。', 'E-NAME:DUPLICATE'],
]) {
  assert.equal(json(rustMod, 1, invalidStage0).error?.code, expectedCode, `Stage0 must reject: ${label}`);
}

parity('audit regressions: brace-lambda match scrutinee, 字节(...) wrapper, 止/则/返 idents & honest 攻(固、固然)', `
型 Box { None; Some(v:i64); }
fn main() -> i64 {
  return match lam(x:i64){return Some(x);}(42) { None => 0; Some(v) => v; };
}`, integer(42));

parity('let wrapping 配 with brace-lambda scrutinee, 字节(...) & honest dependent 攻', `
入口 主。
型 Box 曰 空、装(内 为 整)。
函 留(命甲 为 命、值 为 整、证 为 命甲) 为 整 曰 返 值。
函 攻(固 为 命、证 为 固) 为 整 曰 返 留(固、42、证)。
函 主 为 整 曰
  令 甲 曰 配 lam(x 为 整){返 装(x);}(30) 曰 空 则 0、装(内) 则 内 止、
  令 乙 曰 字节长(字节(「见道」))、
  令 丙 曰 攻(固、固然)、
  返 加(甲、加(乙、减(丙、36)))。
`, integer(42));

parity('valid keyword-named identifiers 止/则/返 in expressions (incl. 返 返 & 返 (返))', `
入口 主。
型 态 曰 则。
函 加甲(甲 为 整) 为 整 曰 令 返 曰 10、返 返。
函 加乙(甲 为 整) 为 整 曰 令 返 曰 10、返 (返)。
函 主 为 整 曰
  令 止 曰 10、
  令 返 曰 10、
  返 加(加(止、返)、加(加甲(0)、加(加乙(0)、配 则 曰 则 则 2 止)))。
`, integer(42));

for (const [input, code] of [
  [`入口 主。函 主 为 整 曰 返 ${'（'.repeat(3000)}0${'）'.repeat(3000)}。`, 'E-LIMIT:DELIMITER-DEPTH'],
  [`入口 主。函 主 为 整 曰 ${'令 甲 曰 0、'.repeat(2000)}返 1。`, 'E-LIMIT:PARSE-DEPTH'],
  [Uint8Array.of(0xc0, 0xaf), 'E-ENCODING'],
]) {
  assert.equal(json(stage2Mod, 1, input).error?.code, code, `Stage2 bound ${code}`);
}
console.log('PASS WEN4b-9: All 14 cross-compiler negative parity checks & Stage 2 classical depth bounds');
