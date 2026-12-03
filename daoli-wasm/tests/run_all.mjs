#!/usr/bin/env node
/**
 * Unified one-command verification runner for `daoli-wasm` (Phase 4A + Phase 4B).
 */
import { execFileSync } from "node:child_process";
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

function run(label, cmd, args, cwd = repoRoot) {
  console.log(`\n=== ${label} ===`);
  execFileSync(cmd, args, { cwd, env, stdio: "inherit" });
}

run("1. Rust workspace tests (6 crates, 0 external deps)", "cargo", [
  "test",
  "--manifest-path",
  "daoli-wasm/Cargo.toml",
]);
run("2. Build all 3 zero-WASI release WASM artifacts", "cargo", [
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
]);
run("3. Node 23 Kernel WASM K-ATK gate", nodeBin, [
  "daoli-wasm/tests/test_kernel_wasm.mjs",
]);
run("4. Lean 4.30 K-ATK-12 zero-axiom gate", "python3", [
  "-B",
  "daoli-wasm/scripts/verify_lean4_zero_axiom.py",
]);
run("5. Node 23 Stage -1 differential harness (PRC1+PRC2+PRC3+FB4+dcert)", nodeBin, [
  "daoli-wasm/tests/diff_harness.mjs",
]);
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
console.log("\n=== 12. Repository hygiene checks (board + lean manifest sync) ===");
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

run("13. Python WASM bridge (four release modules)", "python3", [
  "-B", "-O", "-m", "unittest", "discover", "-s", "daoli-wasm/bridge", "-p", "test_*.py", "-v",
]);

if (hygienePassed) {
  console.log("\nALL 13 PHASE 4A + 4B VERIFICATION STAGES PASSED.");
} else {
  console.error("\n12/13 stages passed. Stage 12 repository hygiene failed.");
  process.exitCode = 1;
}
