#!/usr/bin/env node
/**
 * Unified one-command verification runner for `daoli-wasm` (Phase 4A + Phase 4B).
 */
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { copyFileSync, existsSync, mkdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const daoliWasmDir = path.resolve(__dirname, "..");
const repoRoot = path.resolve(daoliWasmDir, "..");

const cargoBin = path.join(process.env.HOME || "", ".cargo/bin");
const env = {
  ...process.env,
  PATH: `${cargoBin}:${process.env.PATH || ""}`,
  CARGO_BUILD_JOBS: "2",
  PYTHONDONTWRITEBYTECODE: "1",
};

const nodeBin = process.execPath;
const p3f01Rel =
  "experiments/guarded-alignment-runtime/guarded_alignment/prc_cases/phase3_fresh/p3f01.json";
const hasSiblingPrc1 =
  existsSync(path.join(repoRoot, p3f01Rel)) ||
  existsSync(path.join(path.dirname(repoRoot), "prc1-compiler", p3f01Rel));

const skippedSiblingChecks = [];

function run(label, cmd, args, cwd = repoRoot, extraEnv = undefined) {
  console.log(`\n=== ${label} ===`);
  execFileSync(cmd, args, {
    cwd,
    env: extraEnv ? { ...env, ...extraEnv } : env,
    stdio: "inherit",
  });
}

function verifyZeroImportZeroFloatWasm(name) {
  const wasmPath = path.join(
    daoliWasmDir,
    "target/wasm32-unknown-unknown/release",
    `${name}.wasm`,
  );
  const bytes = readFileSync(wasmPath);
  assert.equal(WebAssembly.validate(bytes), true, `${name}: invalid WASM`);
  const mod = new WebAssembly.Module(bytes);
  assert.equal(WebAssembly.Module.imports(mod).length, 0, `${name}: expected 0 imports`);
  assert.deepEqual(
    WebAssembly.Module.exports(mod)
      .map((e) => e.name)
      .sort(),
    ["daoli_alloc", "daoli_invoke", "daoli_reset", "memory"],
    `${name}: unexpected export ABI`,
  );

  let p = 8;
  const uleb = () => {
    let n = 0;
    let shift = 0;
    while (true) {
      const b = bytes[p++];
      n += (b & 0x7f) * 2 ** shift;
      if ((b & 0x80) === 0) return n;
      shift += 7;
    }
  };
  const sleb = () => {
    while ((bytes[p++] & 0x80) !== 0) {}
  };
  const checkValType = (t, where) => {
    assert.notEqual(t, 0x7d, `${name}: f32 forbidden in ${where}`);
    assert.notEqual(t, 0x7c, `${name}: f64 forbidden in ${where}`);
  };
  const floatOpcodes = new Set([
    0x2a, 0x2b, 0x38, 0x39, 0x43, 0x44,
    0x5b, 0x5c, 0x5d, 0x5e, 0x5f, 0x60, 0x61, 0x62, 0x63, 0x64, 0x65, 0x66,
  ]);
  for (let op = 0x8b; op <= 0xa6; op++) floatOpcodes.add(op);
  for (let op = 0xb2; op <= 0xbf; op++) floatOpcodes.add(op);

  while (p < bytes.length) {
    const id = bytes[p++];
    const len = uleb();
    const end = p + len;
    if (id === 1) {
      const count = uleb();
      for (let i = 0; i < count; i++) {
        assert.equal(bytes[p++], 0x60);
        const np = uleb();
        for (let j = 0; j < np; j++) checkValType(bytes[p++], "type param");
        const nr = uleb();
        for (let j = 0; j < nr; j++) checkValType(bytes[p++], "type result");
      }
      assert.equal(p, end);
    } else if (id === 10) {
      const fnCount = uleb();
      for (let f = 0; f < fnCount; f++) {
        const bodySize = uleb();
        const bodyEnd = p + bodySize;
        const localGroups = uleb();
        for (let g = 0; g < localGroups; g++) {
          uleb();
          checkValType(bytes[p++], "local");
        }
        while (p < bodyEnd) {
          const op = bytes[p++];
          assert.ok(!floatOpcodes.has(op), `${name}: float opcode 0x${op.toString(16)} forbidden`);
          if (op === 0x02 || op === 0x03 || op === 0x04) {
            const bt = bytes[p];
            checkValType(bt, "blocktype");
            if (bt === 0x40 || bt === 0x7f || bt === 0x7e || bt === 0x7b || bt === 0x70 || bt === 0x6f) {
              p++;
            } else {
              sleb();
            }
          } else if (
            op === 0x0c || op === 0x0d || op === 0x10 || op === 0x12 ||
            op === 0x20 || op === 0x21 || op === 0x22 || op === 0x23 ||
            op === 0x24 || op === 0x3f || op === 0x40
          ) {
            uleb();
          } else if (op === 0x0e) {
            const n = uleb();
            for (let i = 0; i <= n; i++) uleb();
          } else if (op === 0x11 || op === 0x13) {
            uleb();
            uleb();
          } else if (op === 0x1c) {
            const n = uleb();
            for (let i = 0; i < n; i++) checkValType(bytes[p++], "select_t");
          } else if (op >= 0x28 && op <= 0x3e) {
            uleb();
            uleb();
          } else if (op === 0x41 || op === 0x42) {
            sleb();
          } else if (op === 0xfc) {
            const sub = uleb();
            assert.ok(sub > 7, `${name}: float trunc opcode 0xfc ${sub} forbidden`);
            if (sub === 8 || sub === 10 || sub === 12) {
              uleb();
              uleb();
            } else if (sub === 9 || sub === 11 || sub >= 13) {
              uleb();
            }
          }
        }
        assert.equal(p, bodyEnd);
      }
      assert.equal(p, end);
    } else {
      p = end;
    }
  }
  console.log(`PASS ${name}.wasm: ${bytes.length} bytes, 0 imports, 0 float types/opcodes`);
}

if (hasSiblingPrc1) {
  run("1. Rust workspace tests (12 crates, 0 external deps)", "cargo", [
    "test",
    "--manifest-path",
    "daoli-wasm/Cargo.toml",
    "--no-fail-fast",
  ]);
} else {
  const skipNote =
    "prc1_all_67_and_manifest (sibling prc1-compiler corpus absent in this checkout)";
  skippedSiblingChecks.push(`Stage 1: ${skipNote}`);
  run(
    "1. Rust workspace tests (12 crates, 0 external deps; skipping prc1_all_67_and_manifest)",
    "cargo",
    [
      "test",
      "--manifest-path",
      "daoli-wasm/Cargo.toml",
      "--no-fail-fast",
      "--",
      "--skip",
      "prc1_all_67_and_manifest",
    ],
  );
}
run("2. Build all 6 zero-WASI release WASM artifacts", "cargo", [
  "build",
  "--manifest-path",
  "daoli-wasm/Cargo.toml",
  "--release",
  "--target",
  "wasm32-unknown-unknown",
  "-p",
  "daoli-kernel-wasm",
  "-p",
  "daoli-core-wasm",
  "-p",
  "daoli-stage0-wasm",
  "-p",
  "daoli-elab-wasm",
  "-p",
  "daoli-smt-wasm",
  "-p",
  "daoli-cgg-wasm",
]);
console.log("\n=== 2b. Verify 0 imports + 0 floats on all 6 release WASMs ===");
for (const name of [
  "daoli_kernel_wasm",
  "daoli_core_wasm",
  "daoli_stage0_wasm",
  "daoli_elab_wasm",
  "daoli_smt_wasm",
  "daoli_cgg_wasm",
]) {
  verifyZeroImportZeroFloatWasm(name);
}
run("3. Node 23 Kernel WASM K-ATK gate", nodeBin, [
  "daoli-wasm/tests/test_kernel_wasm.mjs",
]);
run("4. Lean 4.30 K-ATK-12 zero-axiom gate", "python3", [
  "-B",
  "daoli-wasm/scripts/verify_lean4_zero_axiom.py",
]);
if (hasSiblingPrc1) {
  run("5. Node 23 Stage -1 differential harness (PRC1+PRC2+PRC3+FB4+dcert)", nodeBin, [
    "daoli-wasm/tests/diff_harness.mjs",
  ]);
} else {
  const skipNote = `diff_harness.mjs (sibling prc1-compiler corpus ${p3f01Rel} absent in this checkout)`;
  console.log(`\n=== 5. Node 23 Stage -1 differential harness ===`);
  console.log(`SKIPPED: ${skipNote}`);
  skippedSiblingChecks.push(`Stage 5: ${skipNote}`);
}
run("6. Lean 4.30 Step 4 finite refutation zero-axiom gate", "python3", [
  "-B",
  "daoli-wasm/scripts/verify_step4_lean.py",
]);
run("7. Node 23 Live landed FB4 RLHF lab trace replay", nodeBin, [
  "daoli-wasm/tests/test_fb4_live_trace.mjs",
]);
run("8. Node 23 Stage 0 WASM compiler & K-ATK-14/playground suite", nodeBin, [
  "daoli-wasm/tests/test_stage0_wasm.mjs",
]);
run("9. Node 23 Phase 4B 3-stage bit-exact self-hosting & K-ATK-15 gate", nodeBin, [
  "daoli-wasm/tests/test_bootstrap_phase4b.mjs",
]);
run("10. Node 23 Phase 4B Dual-Referee compiler proof certificates", nodeBin, [
  "daoli-wasm/tests/test_phase4b_proofs.mjs",
]);
run("11. Lean 4.30 Phase 4B 3-theorem zero-axiom & oracle verification", "python3", [
  "-B",
  "daoli-wasm/scripts/verify_phase4b_proofs.py",
]);
run("12. Node 23 Tri-Surface Elaborator & LCF Tactic WASM gate", nodeBin, [
  "daoli-wasm/tests/test_elab_wasm.mjs",
]);
run("13. Lean 4.30 Tri-Surface Elaborator zero-axiom & oracle verification", "python3", [
  "-B",
  "daoli-wasm/scripts/verify_elab_lean.py",
]);
run("14. Node 23 SMT Unbounded Situationality & Turn-Seam WASM gate", nodeBin, [
  "daoli-wasm/tests/test_smt_situationality.mjs",
]);
run("15. Lean 4.30 SMT Witness & Farkas zero-axiom verification", "python3", [
  "-B",
  "daoli-wasm/scripts/verify_smt_lean.py",
]);
run("16. Lean 4.30 CompCert-lite Operational Simulation zero-axiom verification", "python3", [
  "-B",
  "daoli-wasm/scripts/verify_op_sim.py",
]);
run("17. Node 23 Python 3rd dcert referee differential gate", nodeBin, [
  "daoli-wasm/tests/test_referee_py.mjs",
]);
run("18. Python 3rd dcert referee unit tests (referee-py)", "python3", [
  "-B",
  "-O",
  "-m",
  "unittest",
  "discover",
  "-s",
  "daoli-wasm/referee-py",
  "-p",
  "test_*.py",
  "-v",
]);
console.log("\n=== 19. Repository hygiene checks (board + lean manifest sync) ===");
// Both checks are read-only. Preserve each verdict even when the landing queue is occupied.
let hygienePassed = true;
for (const args of [
  ["-B", "tools/research/board.py", "check"],
  ["-B", "-O", "tools/research/tests/test_lean_manifest_sync.py"],
]) {
  console.log("python3", ...args);
  try {
    execFileSync("python3", args, { cwd: repoRoot, env, stdio: "inherit" });
  } catch (error) {
    hygienePassed = false;
    console.error(error.message);
  }
}

if (hasSiblingPrc1) {
  run("20. Python WASM bridge & Dual-Projection Front-Door (bridge/test_*.py)", "python3", [
    "-B", "-O", "-m", "unittest", "discover", "-s", "daoli-wasm/bridge", "-p", "test_*.py", "-v",
  ]);
} else {
  const skipNote =
    "test_phase3_fresh_envelope (sibling prc1-compiler corpus absent in this checkout)";
  skippedSiblingChecks.push(`Stage 20: ${skipNote}`);
  run(
    "20. Python WASM bridge & Dual-Projection Front-Door (bridge/test_*.py; skipping test_phase3_fresh_envelope)",
    "python3",
    [
      "-B",
      "-O",
      "-c",
      [
        "import sys, unittest",
        'suite = unittest.defaultTestLoader.discover("daoli-wasm/bridge", pattern="test_*.py")',
        "def filter_suite(s):",
        "    out = unittest.TestSuite()",
        "    for item in s:",
        "        if isinstance(item, unittest.TestSuite):",
        "            out.addTest(filter_suite(item))",
        '        elif getattr(item, "_testMethodName", None) == "test_phase3_fresh_envelope":',
        '            print("SKIP test_phase3_fresh_envelope (sibling prc1-compiler absent)")',
        "        else:",
        "            out.addTest(item)",
        "    return out",
        "res = unittest.TextTestRunner(verbosity=2).run(filter_suite(suite))",
        "sys.exit(0 if res.wasSuccessful() else 1)",
      ].join("\n"),
    ],
  );
}

run("21. CGG v3.1 WASM & differential parity gate", nodeBin, [
  "daoli-wasm/cgg/test_cgg_wasm.mjs",
]);
const cggWasmSrc = path.join(
  daoliWasmDir,
  "target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm",
);
const cggWasmMirror = path.join(
  daoliWasmDir,
  "cgg/target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm",
);
mkdirSync(path.dirname(cggWasmMirror), { recursive: true });
copyFileSync(cggWasmSrc, cggWasmMirror);
const guardedRuntimeDir = path.join(repoRoot, "experiments/guarded-alignment-runtime");
run(
  "21b. CGG v3.1 Python vs WASM differential tests (test_cgg.py)",
  "python3",
  ["-B", "-O", "-m", "unittest", "experiments/guarded-alignment-runtime/tests/test_cgg.py"],
  repoRoot,
  {
    PYTHONPATH: process.env.PYTHONPATH
      ? `${guardedRuntimeDir}:${process.env.PYTHONPATH}`
      : guardedRuntimeDir,
  },
);

if (hygienePassed) {
  if (skippedSiblingChecks.length > 0) {
    console.log("\n=== Skipped sibling-dependent checks (prc1-compiler absent) ===");
    for (const s of skippedSiblingChecks) {
      console.log(`- ${s}`);
    }
  }
  console.log(
    `\nALL 21 UNIFIED DAOLI-WASM VERIFICATION STAGES PASSED${skippedSiblingChecks.length > 0 ? " (non-sibling checks)" : ""}.`,
  );
} else {
  console.error("\nStage 19 repository hygiene failed.");
  process.exitCode = 1;
}
