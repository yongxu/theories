#!/usr/bin/env node
/**
 * Wen-Core 3-kernel verification gate.
 *
 *   Kernel 1: native Rust `daoli-kernel-v2` (via `wen_core_dump`, which elaborates 00..04.wenc
 *             from an empty Env, runs the coalescence gate (fail-closed on zero-leverage
 *             aliases; cited-but-not-earning contracts are reported), and verifies each DCERT
 *             against its DGOAL).
 *   Kernel 2: zero-import `daoli_kernel_v2_wasm.wasm` re-verifies the same DCERT/DGOAL bytes,
 *             and must reject a 1-bit tampered master certificate.
 *   Kernel 3: real Lean 4 compiles the pure-S1 export and `#print axioms` shows every key
 *             theorem depends on no axioms.
 *
 * Usage: node --no-maglev wen/tests/test_wen_core_3kernel.mjs
 *
 * All artefacts live in a fresh `os.tmpdir()` directory that is removed on exit. Cargo always
 * finishes before Lean starts (never concurrent).
 */

import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __filename = fileURLToPath(import.meta.url);
const wenDir = path.resolve(path.dirname(__filename), "..");
const repoRoot = path.resolve(wenDir, "..");

const wasmCrateDir = path.join(wenDir, "crates", "daoli-kernel-v2-wasm");
const wasmPath = path.join(
  wasmCrateDir,
  "target",
  "wasm32-unknown-unknown",
  "release",
  "daoli_kernel_v2_wasm.wasm",
);
const BUNDLE_KEYS = ["master", "s2_walled_specimen", "s3_walled_specimen"];
// C2-FIREWALL: two walled specimens (a 立封 datum standing on an observation 验 / a stance 愿, each
// with one law citing it) must be refused by the pure export; the two boundary theorems, which are
// theorems about the walls with complete proofs, must be exported and axiom-free.
const WALLED_SPECIMENS = [
  "observed_verdict_specimen",
  "observed_verdict_specimen_bivalent",
  "stance_target_specimen",
  "stance_target_specimen_not_entailed",
];
const BOUNDARY_THEOREMS = ["finite_prefix_not_entails", "param_indep_not_entails"];

function toolEnv(extra = {}) {
  const parts = (process.env.PATH || "").split(path.delimiter).filter(Boolean);
  for (const bin of [path.join(os.homedir(), ".elan", "bin"), path.join(os.homedir(), ".cargo", "bin")]) {
    if (!parts.includes(bin)) parts.unshift(bin);
  }
  return {
    ...process.env,
    PATH: parts.join(path.delimiter),
    CARGO_BUILD_JOBS: process.env.CARGO_BUILD_JOBS || "2",
    LEAN_NUM_THREADS: process.env.LEAN_NUM_THREADS || "1",
    ...extra,
  };
}

function run(label, cmd, args, extraEnv = {}) {
  const t0 = Date.now();
  const res = spawnSync(cmd, args, {
    cwd: repoRoot,
    env: toolEnv(extraEnv),
    encoding: "utf-8",
    stdio: "pipe",
    maxBuffer: 256 * 1024 * 1024,
  });
  const ms = Date.now() - t0;
  if (res.error) {
    throw new Error(`${label}: failed to spawn ${cmd}: ${res.error.message}`);
  }
  if (res.status !== 0) {
    throw new Error(
      `${label}: exit=${res.status} signal=${res.signal}\n--- stdout ---\n${res.stdout}\n--- stderr ---\n${res.stderr}`,
    );
  }
  return { ...res, ms };
}

function assert(cond, msg) {
  if (!cond) throw new Error(`assertion failed: ${msg}`);
}

function wasmVerify(exports, cert, goal) {
  const { memory, daoli_v2_alloc, daoli_v2_verify_dcert, daoli_v2_reset } = exports;
  try {
    const certPtr = daoli_v2_alloc(cert.length);
    const goalPtr = daoli_v2_alloc(goal.length);
    // Fresh view AFTER both allocations: any `memory.grow` detaches older views.
    const mem = new Uint8Array(memory.buffer);
    mem.set(cert, certPtr);
    mem.set(goal, goalPtr);
    const res = BigInt.asUintN(64, BigInt(daoli_v2_verify_dcert(certPtr, cert.length, goalPtr, goal.length)));
    assert(res !== 0n, "daoli_v2_verify_dcert returned 0 (input slice rejected)");
    const ptr = Number((res >> 32n) & 0xffffffffn);
    const len = Number(res & 0xffffffffn);
    const text = new TextDecoder("utf-8", { fatal: true }).decode(new Uint8Array(memory.buffer, ptr, len));
    return JSON.parse(text);
  } finally {
    daoli_v2_reset();
  }
}

function main() {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "wen-core-3kernel-"));
  try {
    // ---- Step A: WASM binary --------------------------------------------------------------
    let wasmBuildMs = 0;
    if (!fs.existsSync(wasmPath)) {
      const r = run("build daoli-kernel-v2-wasm", "cargo", [
        "build",
        "--manifest-path",
        path.join("wen", "crates", "daoli-kernel-v2-wasm", "Cargo.toml"),
        "--release",
        "--target",
        "wasm32-unknown-unknown",
      ]);
      wasmBuildMs = r.ms;
      assert(fs.existsSync(wasmPath), `WASM build produced no ${path.relative(repoRoot, wasmPath)}`);
    }

    // ---- Step B: Kernel 1 (native Rust daoli-kernel-v2) ------------------------------------
    const k1 = run("Kernel 1 wen_core_dump", "cargo", [
      "run",
      "--quiet",
      "--manifest-path",
      path.join("wen", "Cargo.toml"),
      "-p",
      "daoli-wen-core",
      "--bin",
      "wen_core_dump",
      "--",
      "--out-dir",
      tmpDir,
    ]);
    const metaPath = path.join(tmpDir, "meta.json");
    assert(fs.existsSync(metaPath), "meta.json missing");
    const meta = JSON.parse(fs.readFileSync(metaPath, "utf-8"));
    assert(meta.lean_namespace === "WenCoreExport", `lean_namespace=${meta.lean_namespace}`);
    assert(Array.isArray(meta.key_theorems) && meta.key_theorems.length > 0, "key_theorems empty");
    assert(Number.isInteger(meta.exported_theorem_count) && meta.exported_theorem_count >= meta.key_theorems.length,
      `exported_theorem_count=${meta.exported_theorem_count}`);
    assert(meta.exported_theorem_count === 539, `exported_theorem_count=${meta.exported_theorem_count}`);
    // The unified 00..04 workspace: 27 contracts, every one measured; no zero-leverage alias got in.
    assert(meta.coalescence_nodes === 27, `coalescence_nodes=${meta.coalescence_nodes} (want 27 for 00..04)`);
    assert(meta.earning_nodes + meta.terminal_nodes + meta.cited_not_earning_nodes === meta.coalescence_nodes,
      `earning ${meta.earning_nodes} + terminal ${meta.terminal_nodes} + cited ${meta.cited_not_earning_nodes} != ${meta.coalescence_nodes}`);
    assert(Number.isInteger(meta.opaque_barriers) && meta.opaque_barriers >= 1, `opaque_barriers=${meta.opaque_barriers}`);
    const leanExportPath = path.join(tmpDir, "exported_pure_s1.lean");
    assert(fs.existsSync(leanExportPath), "exported_pure_s1.lean missing");
    const files = {};
    for (const k of checkedBundleKeys(meta)) {
      const cert = fs.readFileSync(path.join(tmpDir, `${k}.dcert`));
      const goal = fs.readFileSync(path.join(tmpDir, `${k}.dgoal`));
      assert(cert.length === meta.bundles[k].bytes, `${k}: dcert length ${cert.length} != meta ${meta.bundles[k].bytes}`);
      assert(cert.subarray(0, 6).equals(Buffer.from("DCERT\x02", "latin1")), `${k}: DCERT magic`);
      assert(goal.subarray(0, 6).equals(Buffer.from("DGOAL\x02", "latin1")), `${k}: DGOAL magic`);
      files[k] = { cert, goal };
    }
    assert(meta.bundles.master.root_name === "tier6_full_spine_master" && meta.bundles.master.pure_s1 === true,
      "master bundle must be pure-S1 tier6_full_spine_master");
    assert(meta.bundles.s2_walled_specimen.has_s2 === true && meta.bundles.s2_walled_specimen.pure_s1 === false,
      "s2_walled_specimen must carry S2");
    assert(meta.bundles.s3_walled_specimen.has_s3 === true && meta.bundles.s3_walled_specimen.pure_s1 === false,
      "s3_walled_specimen must carry S3");
    // Fail-closed: exactly the walled specimens are left out of the pure export, each as Tainted.
    assert(Array.isArray(meta.excluded), "meta.excluded missing");
    const excludedNames = meta.excluded.map((e) => e.name).sort();
    assert(JSON.stringify(excludedNames) === JSON.stringify([...WALLED_SPECIMENS].sort()),
      `excluded ${JSON.stringify(excludedNames)} != walled specimens ${JSON.stringify(WALLED_SPECIMENS)}`);
    assert(meta.excluded.every((e) => e.reason === "Tainted"), `excluded reasons ${JSON.stringify(meta.excluded)}`);
    assert(meta.excluded_count === WALLED_SPECIMENS.length, `excluded_count=${meta.excluded_count}`);
    // The boundary theorems are pure: key theorems, so Kernel 3 checks them axiom-free below.
    for (const thm of BOUNDARY_THEOREMS) {
      assert(meta.boundary_theorems.includes(thm) && meta.key_theorems.includes(thm), `${thm} not a key theorem`);
    }

    // ---- Step C: Kernel 2 (zero-import WASM) -----------------------------------------------
    const wasmMod = new WebAssembly.Module(fs.readFileSync(wasmPath));
    const imports = WebAssembly.Module.imports(wasmMod);
    assert(imports.length === 0, `WASM kernel has ${imports.length} imports: ${JSON.stringify(imports)}`);
    const { exports } = new WebAssembly.Instance(wasmMod, {});
    for (const name of ["memory", "daoli_v2_alloc", "daoli_v2_verify_dcert", "daoli_v2_reset"]) {
      assert(name in exports, `WASM export ${name} missing`);
    }
    assert(exports.memory instanceof WebAssembly.Memory, "memory is not a WebAssembly.Memory");
    for (const k of BUNDLE_KEYS) {
      const want = meta.bundles[k];
      const res = wasmVerify(exports, files[k].cert, files[k].goal);
      assert(res.ok === true, `${k}: WASM ok=false ${JSON.stringify(res)}`);
      assert(res.goal_bound === true, `${k}: goal_bound`);
      assert(res.root_name === want.root_name, `${k}: root_name ${res.root_name} != ${want.root_name}`);
      assert(res.sha256 === want.sha256, `${k}: sha256 ${res.sha256} != ${want.sha256}`);
      assert(res.pure_s1 === want.pure_s1, `${k}: pure_s1 ${res.pure_s1} != ${want.pure_s1}`);
      assert(res.wall_taint && res.wall_taint.label === want.wall, `${k}: wall ${res.wall_taint?.label} != ${want.wall}`);
      assert(res.wall_taint.has_s2 === want.has_s2, `${k}: has_s2`);
      assert(res.wall_taint.has_s3 === want.has_s3, `${k}: has_s3`);
      assert(res.decl_count === want.decl_count, `${k}: decl_count ${res.decl_count} != ${want.decl_count}`);
    }
    // 1-bit tamper inside the payload (before the 32-byte SHA-256 trailer).
    const tamperedCert = Buffer.from(files.master.cert);
    const flipAt = Math.floor(tamperedCert.length / 2);
    assert(flipAt >= 6 && flipAt < tamperedCert.length - 32, "tamper offset not inside payload");
    tamperedCert[flipAt] ^= 0x01;
    const tampered = wasmVerify(exports, tamperedCert, files.master.goal);
    assert(tampered.ok === false, `1-bit tampered master accepted: ${JSON.stringify(tampered)}`);

    // ---- Step D: Kernel 3 (real Lean 4), strictly after Cargo has exited --------------------
    const ns = meta.lean_namespace;
    let checkSrc = fs.readFileSync(leanExportPath, "utf-8");
    if (!checkSrc.endsWith("\n")) checkSrc += "\n";
    checkSrc += "\n-- 3-kernel gate: axiom audit of key theorems\n";
    for (const thm of meta.key_theorems) checkSrc += `#print axioms ${ns}.${thm}\n`;
    const checkPath = path.join(tmpDir, "check_3kernel.lean");
    fs.writeFileSync(checkPath, checkSrc);
    const k3 = run("Kernel 3 lean", "lean", ["-DwarningAsError=true", checkPath], { LEAN_NUM_THREADS: "1" });
    const leanOut = `${k3.stdout}\n${k3.stderr}`;
    const missing = meta.key_theorems.filter(
      (thm) => !leanOut.includes(`'${ns}.${thm}' does not depend on any axioms`),
    );
    assert(missing.length === 0, `Lean did not report axiom-free for: ${missing.join(", ")}\n${leanOut}`);

    const m = meta.bundles.master;
    console.log(
      `[PASS] test_wen_core_3kernel | bundles=${BUNDLE_KEYS.length} (K1 Rust + K2 WASM, 0 imports, ` +
        `1-bit tamper rejected: ${tampered.error_code}) | lean exported_theorems=${meta.exported_theorem_count} ` +
        `key_theorems_axiom_free=${meta.key_theorems.length}/${meta.key_theorems.length} ` +
        `(boundary theorems ${BOUNDARY_THEOREMS.length} in) | excluded=${meta.excluded_count} walled specimens | ` +
        `master ${m.root_name} ${m.bytes} B sha256=${m.sha256} | ` +
        `contracts=${meta.coalescence_nodes} earning=${meta.earning_nodes} terminal=${meta.terminal_nodes} ` +
        `cited_not_earning=${meta.cited_not_earning_nodes} opaque_barriers=${meta.opaque_barriers} | ` +
        `ms: wasm_build=${wasmBuildMs} k1=${k1.ms} lean=${k3.ms}`,
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

function checkedBundleKeys(meta) {
  assert(meta.bundles && typeof meta.bundles === "object", "meta.bundles missing");
  for (const k of BUNDLE_KEYS) assert(k in meta.bundles, `meta.bundles.${k} missing`);
  return BUNDLE_KEYS;
}

try {
  main();
} catch (e) {
  console.error(`[FAIL] test_wen_core_3kernel: ${e.message}`);
  process.exit(1);
}
