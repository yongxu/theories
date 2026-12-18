#!/usr/bin/env node
// Reproducible Node 23 (--no-maglev) E2E verifier for daoli-wen4-exec wasm32 artifacts.
// Checks WebAssembly.validate, zero imports, zero floats (scanZeroFloatWasm),
// live execution of 08_turing_gcd_subtractive, 09_ranked_exec_promote_yong,
// wen4_kernel.wasm (75 fns, 4-axis WallLattice + 5 iron gates), and wen4_compiler_stage1.wasm (46 fns).

import fs from "node:fs";
import path from "node:path";
import assert from "node:assert/strict";
import crypto from "node:crypto";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const crateRoot = path.resolve(__dirname, "..");
const wenRoot = path.resolve(crateRoot, "..", "..");

const { scanZeroFloatWasm } = await import(
  path.join(wenRoot, "runtime", "daoli_host.mjs")
);

function checkModule(filePath, label) {
  const bytes = fs.readFileSync(filePath);
  const sha = crypto.createHash("sha256").update(bytes).digest("hex");
  assert.equal(WebAssembly.validate(bytes), true, `${label}: WebAssembly.validate failed`);
  scanZeroFloatWasm(bytes, label);
  const mod = new WebAssembly.Module(bytes);
  const imports = WebAssembly.Module.imports(mod);
  assert.equal(imports.length, 0, `${label}: expected 0 imports, got ${imports.length}`);
  const inst = new WebAssembly.Instance(mod, {});
  const exportsList = WebAssembly.Module.exports(mod);
  console.log(
    `PASS ${label}: ${bytes.length} B, sha256=${sha}, imports=0, floats=0, exports=${exportsList.length}`
  );
  return { bytes, sha, mod, inst, exportsList };
}

// 1. 08_turing_gcd_subtractive.wen4
const gcdMod = checkModule(
  path.join(crateRoot, "target", "wen4_08_gcd.wasm"),
  "08_turing_gcd_subtractive"
);
const gcd = gcdMod.inst.exports["更相减损求等数"];
const gcdMain = gcdMod.inst.exports["main"];
assert.equal(gcd(12n, 8n, 1000n), 4n);
assert.equal(gcdMain(12n, 8n, 1000n), 4n);
assert.equal(gcd(48n, 18n, 1000n), 6n);
assert.equal(gcd(1071n, 462n, 1000n), 21n);
assert.equal(gcd(17n, 13n, 1000n), 1n);
assert.equal(gcd(1071n, 462n, 1n), -1n);
assert.equal(gcdMod.inst.exports.wen4_meta_has_eff(), 1);
assert.equal(gcdMod.inst.exports.wen4_meta_has_s2(), 0);
assert.equal(gcdMod.inst.exports.wen4_meta_has_s3(), 0);
assert.equal(gcdMod.inst.exports.wen4_meta_has_u(), 0);

// 2. 09_ranked_exec_promote_yong.wen4
const p09 = checkModule(
  path.join(crateRoot, "target", "wen4_09_promote.wasm"),
  "09_ranked_exec_promote_yong"
);
const stepFn = p09.inst.exports["算器历步"];
assert.equal(stepFn(10n, 2n), 4n);
assert.equal(stepFn(11n, 3n), 3n);
assert.equal(stepFn(2n, 5n), 0n);
assert.equal(p09.inst.exports.wen4_meta_has_eff(), 0);
assert.equal(p09.inst.exports.wen4_meta_erased_count(), 1);

// 3. wen/web/dist/wen4_kernel.wasm (all 6 files, 75 fns)
const kern = checkModule(
  path.join(wenRoot, "web", "dist", "wen4_kernel.wasm"),
  "wen4_kernel.wasm"
);
const ke = kern.inst.exports;
assert.equal(ke.wen4_meta_fn_count(), 75);
const w0 = ke["纯理底壁"]();
const ws2 = ke["验壁构造"]();
const ws3 = ke["愿壁构造"]();
const wu = ke["闻壁构造"]();
const weff = ke["运壁构造"]();
assert.equal(ke["判纯理一"](w0), 1n);
assert.equal(ke["判纯理一"](ws2), 0n);
assert.equal(ke["判纯理一"](ws3), 0n);
assert.equal(ke["判纯理一"](wu), 0n);
assert.equal(ke["判纯理一"](weff), 0n);
assert.equal(ke["格壁不逾"](w0, ws2), 1n);
assert.equal(ke["格壁不逾"](ws2, w0), 0n);
assert.equal(ke["格壁不逾"](ws2, ws3), 0n);
assert.equal(ke["格壁不逾"](ws3, ws2), 0n);
const w23 = ke["格壁并算"](ws2, ws3);
assert.equal(ke["格壁不逾"](ws2, w23), 1n);
assert.equal(ke["格壁不逾"](ws3, w23), 1n);
assert.equal(ke["格壁不逾"](wu, w23), 0n);
assert.equal(ke["判纯理一"](ke["卸去运壁"](weff)), 1n);

const mem64 = new BigInt64Array(ke.memory.buffer);
const rGate1Fail = ke["核五道铁门"](10n, w0, weff, 0n, 0n, 0n, 0n);
const rGate2Fail = ke["核五道铁门"](11n, w0, wu, 0n, 0n, 0n, 0n);
const rGate3Fail = ke["核五道铁门"](11n, w0, ws3, 0n, 0n, 0n, 0n);
const rGate4Fail = ke["核五道铁门"](11n, w0, ws2, 0n, 0n, 0n, 0n);
const rGate5Fail = ke["核五道铁门"](11n, w0, w0, 1n, 2n, 1n, 3n);
const rGatePass = ke["核五道铁门"](10n, w0, w0, 1n, 3n, 1n, 2n);
const tag = (ptr) => mem64[Number(ptr) / 8];
const payload = (ptr) => mem64[Number(ptr) / 8 + 1];
assert.notEqual(tag(rGate1Fail), tag(rGatePass));
assert.equal(tag(rGate1Fail), tag(rGate2Fail));
assert.equal(tag(rGate1Fail), tag(rGate3Fail));
assert.equal(tag(rGate1Fail), tag(rGate4Fail));
assert.equal(tag(rGate1Fail), tag(rGate5Fail));
const errCodes = new Set([
  payload(rGate1Fail),
  payload(rGate2Fail),
  payload(rGate3Fail),
  payload(rGate4Fail),
  payload(rGate5Fail),
]);
assert.equal(errCodes.size, 5);
assert.equal(payload(rGatePass), w0);

// 4. wen/web/dist/wen4_compiler_stage1.wasm (all 6 files, 46 fns)
const comp = checkModule(
  path.join(wenRoot, "web", "dist", "wen4_compiler_stage1.wasm"),
  "wen4_compiler_stage1.wasm"
);
assert.equal(comp.inst.exports.wen4_meta_fn_count(), 141);
assert.equal(typeof comp.inst.exports["wen4_alloc"], "function");
assert.equal(typeof comp.inst.exports["wen4_compile"], "function");
assert.equal(typeof comp.inst.exports["自举二阶编三阶"], "function");
assert.equal(typeof comp.inst.exports["单次全流水线编译"], "function");
assert.equal(typeof comp.inst.exports["一动分轨擦除全模块"], "function");
assert.equal(typeof comp.inst.exports["发射完整机码模块"], "function");

console.log("ALL LIVE NODE 23 WASM32 CHECKS PASSED.");
