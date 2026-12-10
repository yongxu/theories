#!/usr/bin/env node
// M6 Track A: Real Three-Stage Bit-For-Bit Self-Hosting Fixed-Point & Anti-Cheating Verifier.
//
// Proves in Node 23 (--no-maglev) with zero imports and zero floats:
//   1. stage1.wasm (Rust-compiled) compiles wen/wen4-compiler/*.wen4 -> wen4_compiler_stage2.wasm
//   2. stage2.wasm (self-compiled) compiles wen/wen4-compiler/*.wen4 -> wen4_compiler_stage3.wasm
//   3. sha256(stage2) === sha256(stage3) (and byte-for-byte Buffer.compare === 0; also stage1 === stage2)
//   4. Anti-cheating (a): stage2 compiles 08_turing_gcd_subtractive.wen4 -> live gcd(1071,462,1000)===21n, gcd(12,8,1000)===4n
//   5. Anti-cheating (b): stage2 compiles wen/wen4-kernel/*.wen4 -> wen4_kernel_from_stage2.wasm -> live 核五道铁门 (5 errors + pass)
//   6. Anti-cheating (c): stage2 compiles unseen Fibonacci + 09 promote-yong, and rejects 07 totality leak & Western brackets

import fs from "node:fs";
import path from "node:path";
import assert from "node:assert/strict";
import crypto from "node:crypto";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const crateRoot = path.resolve(__dirname, "..");
const wenRoot = path.resolve(crateRoot, "..", "..");
const distDir = path.join(wenRoot, "web", "dist");

const { scanZeroFloatWasm } = await import(
  path.join(wenRoot, "runtime", "daoli_host.mjs")
);

const COMPILER_FILES = [
  "编词法.wen4",
  "编句法.wen4",
  "编一动擦除.wen4",
  "编规范形.wen4",
  "编机码发射.wen4",
  "编主入口.wen4",
];

const KERNEL_FILES = [
  "核格壁.wen4",
  "核施域.wen4",
  "核层阶.wen4",
  "核项归约.wen4",
  "核境校验.wen4",
  "核证解码.wen4",
];

function sha256(bytes) {
  return crypto.createHash("sha256").update(bytes).digest("hex");
}

function auditWasm(bytes, label) {
  assert.equal(WebAssembly.validate(bytes), true, `${label}: WebAssembly.validate failed`);
  scanZeroFloatWasm(bytes, label);
  const mod = new WebAssembly.Module(bytes);
  const imports = WebAssembly.Module.imports(mod);
  assert.equal(imports.length, 0, `${label}: expected 0 imports, got ${imports.length}`);
  return mod;
}

function compileWithWasm(compilerBytes, sourceText, label) {
  const mod = auditWasm(compilerBytes, `${label} (host compiler)`);
  const inst = new WebAssembly.Instance(mod, {});
  const ex = inst.exports;
  assert.equal(typeof ex.wen4_alloc, "function", `${label}: missing wen4_alloc`);
  assert.equal(typeof ex.wen4_compile, "function", `${label}: missing wen4_compile`);

  const srcBytes = new TextEncoder().encode(sourceText);
  const srcPtr = ex.wen4_alloc(srcBytes.length);
  assert.ok(srcPtr >= 4096, `${label}: invalid alloc ptr ${srcPtr}`);
  new Uint8Array(ex.memory.buffer, srcPtr, srcBytes.length).set(srcBytes);

  const packed = ex.wen4_compile(srcPtr, srcBytes.length);
  const outPtr = Number(packed >> 32n);
  const outLen = Number(packed & 0xffffffffn);
  if (outLen === 0) {
    return null;
  }
  return new Uint8Array(ex.memory.buffer, outPtr, outLen).slice();
}

const compSource = COMPILER_FILES.map((f) =>
  fs.readFileSync(path.join(wenRoot, "wen4-compiler", f), "utf8")
).join("\n");

const kernelSource = KERNEL_FILES.map((f) =>
  fs.readFileSync(path.join(wenRoot, "wen4-kernel", f), "utf8")
).join("\n");

// 1. Load & audit Stage 1
const stage1Path = path.join(distDir, "wen4_compiler_stage1.wasm");
const stage1Bytes = fs.readFileSync(stage1Path);
auditWasm(stage1Bytes, "wen4_compiler_stage1.wasm");
const sha1 = sha256(stage1Bytes);

// 2. Stage 1 compiles wen/wen4-compiler/*.wen4 -> Stage 2
const stage2Bytes = compileWithWasm(stage1Bytes, compSource, "stage1->stage2");
assert.ok(stage2Bytes && stage2Bytes.length > 0, "stage1->stage2 failed");
auditWasm(stage2Bytes, "wen4_compiler_stage2.wasm");
const sha2 = sha256(stage2Bytes);
fs.writeFileSync(path.join(distDir, "wen4_compiler_stage2.wasm"), stage2Bytes);

// 3. Stage 2 compiles wen/wen4-compiler/*.wen4 -> Stage 3
const stage3Bytes = compileWithWasm(stage2Bytes, compSource, "stage2->stage3");
assert.ok(stage3Bytes && stage3Bytes.length > 0, "stage2->stage3 failed");
auditWasm(stage3Bytes, "wen4_compiler_stage3.wasm");
const sha3 = sha256(stage3Bytes);
fs.writeFileSync(path.join(distDir, "wen4_compiler_stage3.wasm"), stage3Bytes);

// Bit-for-bit self-hosting fixed point!
assert.equal(sha2, sha3, "FIXED POINT FAILED: sha256(stage2) !== sha256(stage3)");
assert.equal(
  Buffer.compare(Buffer.from(stage2Bytes), Buffer.from(stage3Bytes)),
  0,
  "FIXED POINT FAILED: byte mismatch between stage2 and stage3"
);
assert.equal(sha1, sha2, "stage1 === stage2 exact correspondence check");

console.log(`PASS stage1: ${stage1Bytes.length} B, sha256=${sha1}, imports=0, floats=0`);
console.log(`PASS stage2: ${stage2Bytes.length} B, sha256=${sha2}, imports=0, floats=0`);
console.log(`PASS stage3: ${stage3Bytes.length} B, sha256=${sha3}, imports=0, floats=0`);
console.log("PASS SELF-HOSTING BIT-FOR-BIT FIXED POINT: stage1 === stage2 === stage3");

// 4. Anti-cheating Proof (a): stage2 compiles 08_turing_gcd_subtractive.wen4
const src08 = fs.readFileSync(
  path.join(wenRoot, "tests", "wen4_corpus", "08_turing_gcd_subtractive.wen4"),
  "utf8"
);
const gcdBytes = compileWithWasm(stage2Bytes, src08, "stage2->08_gcd");
assert.ok(gcdBytes && gcdBytes.length > 0, "stage2->08_gcd failed");
assert.notEqual(sha256(gcdBytes), sha2, "08_gcd must differ from stage2");
const gcdMod = auditWasm(gcdBytes, "08_gcd_from_stage2");
const gcdInst = new WebAssembly.Instance(gcdMod, {});
const gcdFn = gcdInst.exports["更相减损求等数"];
assert.equal(gcdFn(1071n, 462n, 1000n), 21n);
assert.equal(gcdFn(12n, 8n, 1000n), 4n);
assert.equal(gcdFn(48n, 18n, 1000n), 6n);
assert.equal(gcdFn(17n, 13n, 1000n), 1n);
assert.equal(gcdFn(1071n, 462n, 1n), -1n);
assert.equal(gcdInst.exports.wen4_meta_has_eff(), 1);
console.log(
  `PASS anti-cheat (a) 08_gcd_from_stage2: ${gcdBytes.length} B, sha256=${sha256(gcdBytes)}, gcd(1071,462)=21, gcd(12,8)=4, fuel=1 -> -1`
);

// 5. Anti-cheating Proof (b): stage2 compiles wen/wen4-kernel/*.wen4 -> wen4_kernel_from_stage2.wasm
const kernelFromStage2 = compileWithWasm(stage2Bytes, kernelSource, "stage2->wen4_kernel");
assert.ok(kernelFromStage2 && kernelFromStage2.length > 0, "stage2->wen4_kernel failed");
assert.notEqual(sha256(kernelFromStage2), sha2, "wen4_kernel must differ from stage2");
const kernMod = auditWasm(kernelFromStage2, "wen4_kernel_from_stage2.wasm");
fs.writeFileSync(path.join(distDir, "wen4_kernel_from_stage2.wasm"), kernelFromStage2);

const ke = new WebAssembly.Instance(kernMod, {}).exports;
assert.equal(ke.wen4_meta_fn_count(), 75);
const w0 = ke["纯理底壁"]();
const ws2 = ke["验壁构造"]();
const ws3 = ke["愿壁构造"]();
const wu = ke["闻壁构造"]();
const weff = ke["运壁构造"]();
assert.equal(ke["判纯理一"](w0), 1n);
assert.equal(ke["判纯理一"](ws2), 0n);
assert.equal(ke["判纯理一"](ke["卸去运壁"](weff)), 1n);
assert.equal(ke["格壁不逾"](w0, ws2), 1n);
assert.equal(ke["格壁不逾"](ws2, ws3), 0n);

const mem64 = new BigInt64Array(ke.memory.buffer);
const tag = (ptr) => mem64[Number(ptr) / 8];
const payload = (ptr) => mem64[Number(ptr) / 8 + 1];
const r1 = ke["核五道铁门"](10n, w0, weff, 0n, 0n, 0n, 0n);
const r2 = ke["核五道铁门"](11n, w0, wu, 0n, 0n, 0n, 0n);
const r3 = ke["核五道铁门"](11n, w0, ws3, 0n, 0n, 0n, 0n);
const r4 = ke["核五道铁门"](11n, w0, ws2, 0n, 0n, 0n, 0n);
const r5 = ke["核五道铁门"](11n, w0, w0, 1n, 2n, 1n, 3n);
const rp = ke["核五道铁门"](10n, w0, w0, 1n, 3n, 1n, 2n);
assert.notEqual(tag(r1), tag(rp));
assert.equal(tag(r1), tag(r2));
assert.equal(tag(r1), tag(r3));
assert.equal(tag(r1), tag(r4));
assert.equal(tag(r1), tag(r5));
const errCodes = new Set([payload(r1), payload(r2), payload(r3), payload(r4), payload(r5)]);
assert.equal(errCodes.size, 5);
assert.equal(payload(rp), w0);
console.log(
  `PASS anti-cheat (b) wen4_kernel_from_stage2.wasm: ${kernelFromStage2.length} B, sha256=${sha256(kernelFromStage2)}, 75 fns, 核五道铁门 5 errCodes=${JSON.stringify([...errCodes].map(Number))} + pass OK`
);

// 6. Anti-cheating Proof (c): unseen Fibonacci + 09 promote-yong + fail-closed rejection (07 leak & Western brackets)
const unseenFibSrc = `
立运曰求斐波，入次属自然数：
  令甲为零，令乙为一，令步为零；
  循至步同次乃止：
    令丙为甲益乙；
    易甲为乙；
    易乙为丙；
    易步为继步；
  返甲。乃止。
`;
const fibBytes = compileWithWasm(stage2Bytes, unseenFibSrc, "stage2->unseen_fib");
assert.ok(fibBytes && fibBytes.length > 0);
const fibInst = new WebAssembly.Instance(auditWasm(fibBytes, "unseen_fib_from_stage2"), {});
const fibVals = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map((n) =>
  Number(fibInst.exports["求斐波"](BigInt(n)))
);
assert.deepEqual(fibVals, [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144]);

const src09 = fs.readFileSync(
  path.join(wenRoot, "tests", "wen4_corpus", "09_ranked_exec_promote_yong.wen4"),
  "utf8"
);
const p09Bytes = compileWithWasm(stage2Bytes, src09, "stage2->09_promote");
const p09Inst = new WebAssembly.Instance(auditWasm(p09Bytes, "09_promote_from_stage2"), {});
assert.equal(p09Inst.exports["算器历步"](10n, 2n), 4n);
assert.equal(p09Inst.exports.wen4_meta_has_eff(), 0);

const src07 = fs.readFileSync(
  path.join(wenRoot, "tests", "wen4_corpus", "07_cross_wall_totality_leak.wen4"),
  "utf8"
);
assert.equal(
  compileWithWasm(stage2Bytes, src07, "stage2->07_leak"),
  null,
  "stage2 must fail-closed on E-TOTALITY-LEAK (07)"
);
assert.equal(
  compileWithWasm(stage2Bytes, "立运曰非法(甲)：返甲。乃止。", "stage2->western_reject"),
  null,
  "stage2 must fail-closed on Western brackets"
);
console.log(
  `PASS anti-cheat (c) unseen Fibonacci (${fibBytes.length} B -> fib(12)=144), 09 promote-yong (has_eff=0), 07 leak & Western brackets fail-closed OK`
);
console.log("ALL_STAGE2_STAGE3_SELF_HOSTING_CHECKS_PASSED");
