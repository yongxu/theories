#!/usr/bin/env node
/**
 * Unified Wen 4.0 (05-wen4-first-principles) full-stack acceptance runner.
 *
 * Usage:
 *   node --no-maglev wen/tests/run_wen4_all.mjs
 *
 * Phase C-2/C-3/C-4 archival: retired (C) `daoli-wen4-exec`, `wen4-kernel/`, `wen4-compiler/`
 * (Phase C-2), `daoli-wen4-elab`, `daoli-wen-port` (Phase C-3), and `wen4-li/`, `wen4-meta/`,
 * `wen4-seed-spec/` (Phase C-4) were archived into `wen/history/wen4-archive/` and their gates
 * removed from this runner.
 *
 * Per change, run only the gates for what you touched (AGENTS.md rule 6):
 *   node --no-maglev wen/tests/run_wen4_all.mjs --list
 *   node --no-maglev wen/tests/run_wen4_all.mjs --only wen4-spec-gate,wen4-corpus-gate
 */

import { spawnSync } from "node:child_process";
import { copyFileSync, existsSync, mkdirSync } from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const wenDir = path.resolve(__dirname, "..");
const repoRoot = path.resolve(wenDir, "..");

const argv = process.argv.slice(2);
const args = new Set(argv);
const listOnly = args.has("--list");
// --only a,b  |  --only=a,b  (repeatable): run just the named gates.
const only = new Set();
let onlyGiven = false;
for (let i = 0; i < argv.length; i += 1) {
  let value = null;
  if (argv[i] === "--only") {
    value = argv[i + 1] ?? "";
    i += 1;
  } else if (argv[i].startsWith("--only=")) {
    value = argv[i].slice("--only=".length);
  }
  if (value !== null) {
    onlyGiven = true;
    for (const name of value.split(",").map((s) => s.trim()).filter(Boolean)) only.add(name);
  }
}

function buildEnv(extra = {}) {
  const parts = (process.env.PATH || "").split(path.delimiter).filter(Boolean);
  for (const bin of [path.join(os.homedir(), ".elan", "bin"), path.join(os.homedir(), ".cargo", "bin")]) {
    if (!parts.includes(bin)) parts.unshift(bin);
  }
  return {
    ...process.env,
    PATH: parts.join(path.delimiter),
    PYTHONDONTWRITEBYTECODE: "1",
    ...extra,
  };
}

const py = process.env.PYTHON || "python3";
const nodeBin = process.execPath;

// A skipped test is not a passed one: `node --test` and unittest both exit 0 for it.
function skippedTests(output) {
  const node = [...output.matchAll(/^(?:#|\S) (?:skipped|todo) (\d+)$/gmu)];
  const python = [...output.matchAll(/^OK \(.*?skipped=(\d+)/gmu)];
  return [...node, ...python].reduce((sum, found) => sum + Number(found[1]), 0);
}

const steps = [
  {
    name: "architecture-gate",
    cmd: py,
    args: ["-B", "-O", "formal/scripts/check_architecture.py"],
  },
  {
    name: "m6-zero-western-gate",
    cmd: py,
    args: ["-B", "-O", "wen/tests/verify_m6_zero_western_gate.py"],
  },
  {
    name: "wen4-spec-gate",
    cmd: py,
    args: ["-B", "-O", "wen/spec/verify_wen4_spec.py"],
  },
  {
    name: "wen4-corpus-gate",
    cmd: py,
    args: ["-B", "-O", "wen/tests/wen4_corpus/verify_wen4_corpus.py"],
  },
  {
    name: "wen4-algebra-yu-corpus-gate",
    cmd: py,
    args: ["-B", "-O", "wen/tests/wen4_algebra_yu_corpus/verify_wen4_algebra_yu_corpus.py"],
  },
  {
    name: "cargo-test-wen4-workspace",
    cmd: "cargo",
    args: [
      "test",
      "--manifest-path",
      "wen/Cargo.toml",
      "-p",
      "daoli-kernel-v2",
      "-p",
      "daoli-wen4-goal",
      "-p",
      "daoli-seed",
    ],
    extraEnv: { RUSTFLAGS: "-D warnings" },
  },
  {
    name: "compression-tree-spec-gate",
    cmd: py,
    args: ["-B", "-O", "wen/spec/verify_compression_tree.py", "--check-links"],
  },
  {
    name: "cargo-test-daoli-wen-core",
    cmd: "cargo",
    args: ["test", "--manifest-path", "wen/Cargo.toml", "-p", "daoli-wen-core"],
    extraEnv: { RUSTFLAGS: "-D warnings", CARGO_BUILD_JOBS: "2" },
  },
  {
    // Kernel 1 (Rust) -> Kernel 2 (zero-import WASM, 1-bit tamper) -> Kernel 3 (Lean 4, after Cargo).
    name: "wen-core-3kernel-gate",
    cmd: nodeBin,
    args: ["--no-maglev", "wen/tests/test_wen_core_3kernel.mjs"],
    extraEnv: { CARGO_BUILD_JOBS: "2", LEAN_NUM_THREADS: "1" },
  },
  {
    name: "cargo-test-daoli-kernel-v2-wasm",
    cmd: "cargo",
    args: ["test", "--manifest-path", "wen/crates/daoli-kernel-v2-wasm/Cargo.toml"],
    extraEnv: { RUSTFLAGS: "-D warnings" },
  },
  {
    name: "seed-engine-7gates",
    cmd: nodeBin,
    args: ["--no-maglev", "wen/tests/test_seed_engine_7gates.mjs", "--require-wasm"],
  },
  {
    name: "seed-gate7-holdout",
    cmd: nodeBin,
    args: ["--no-maglev", "wen/tests/test_gate7_holdout.mjs"],
  },
  {
    name: "seed-workbench-e2e",
    cmd: nodeBin,
    args: ["--no-maglev", "wen/tests/test_seed_workbench.mjs"],
  },
  {
    name: "living-reconsider",
    cmd: nodeBin,
    args: ["--no-maglev", "wen/tests/test_living_reconsider.mjs"],
  },
  {
    name: "reading-handoff",
    cmd: nodeBin,
    args: ["--no-maglev", "--test", "wen/tests/test_reading.mjs", "wen/tests/test_reading_edits.mjs", "wen/tests/test_response.mjs",
      "wen/tests/test_choice_order.mjs", "wen/tests/test_choice_words.mjs", "wen/tests/test_choice_time.mjs",
      "wen/tests/test_choice_reply.mjs", "wen/tests/test_choice_reply_oracle.mjs"],
  },
  {
    name: "claim-handoff",
    cmd: nodeBin,
    args: ["--no-maglev", "--test", "wen/tests/test_claim_parse.mjs", "wen/tests/test_claim_logic.mjs",
      "wen/tests/test_claim_record.mjs", "wen/tests/test_claim_words.mjs", "wen/tests/test_claim_draft.mjs",
      "wen/tests/test_claim_builder.mjs", "wen/tests/test_claim_difference.mjs", "wen/tests/test_claim_compare.mjs",
      "wen/tests/test_claim_trace.mjs", "wen/tests/test_replay_claim.mjs"],
  },
  {
    name: "revision-handoff",
    cmd: nodeBin,
    args: ["--no-maglev", "--test", "wen/tests/test_revision_claims.mjs",
      "wen/tests/test_revision_consent.mjs", "wen/tests/test_revision_contrasts.mjs", "wen/tests/test_revision_pause.mjs",
      "wen/tests/test_revision_issue.mjs", "wen/tests/test_revision_session.mjs", "wen/tests/test_revision_replacement.mjs",
      "wen/tests/test_inquiry_session.mjs", "wen/tests/test_inquiry_limits.mjs"],
  },
  {
    name: "use-review",
    cmd: nodeBin,
    args: ["--no-maglev", "--test", "wen/tests/test_use_review.mjs",
      "wen/tests/test_use_review_cli.mjs", "wen/tests/test_use_review_handoff.mjs",
      "wen/tests/test_citation_copy.mjs", "wen/tests/test_audit_brake.mjs"],
  },
  {
    name: "use-review-sources",
    cmd: py,
    args: ["-B", "-m", "unittest", "wen.tests.test_recheck_citations", "wen.tests.test_review_coverage", "wen.tests.test_review_continuation",
      "wen.tests.test_named_links", "wen.tests.test_audit_citations", "wen.tests.test_renew_brake"],
  },
  {
    name: "revision-vote",
    cmd: nodeBin,
    args: ["--no-maglev", "--test", "wen/tests/test_vote_replay.mjs"],
  },
  {
    name: "reading-bridge-contract",
    cmd: py,
    args: ["-B", "-O", "-m", "unittest", "discover", "-s", "wen/tests", "-p", "test_reading_bridge.py"],
  },
  {
    name: "response-bridge-contract",
    cmd: py,
    args: ["-B", "-O", "-m", "unittest", "wen.tests.test_response_bridge", "wen.tests.test_order_bridge"],
  },
  {
    name: "wen4-workbench-e2e",
    cmd: nodeBin,
    args: ["--no-maglev", "wen/tests/test_wen4_workbench.mjs"],
  },
  {
    name: "unified-workbench",
    cmd: nodeBin,
    args: ["--no-maglev", "wen/tests/test_unified_workbench.mjs"],
  },
  {
    name: "wen4-split-witness-drift-ladder",
    cmd: nodeBin,
    args: ["--test", "wen/tests/test_split_witness_workbench.mjs"],
  },
  {
    name: "seed-bridge-and-replayer",
    cmd: py,
    args: ["-B", "-O", "wen/bridge/test_seed_bridge_and_replayer.py"],
  },
  {
    name: "referee-py-suite",
    cmd: py,
    args: ["-B", "-O", "-m", "unittest", "discover", "-s", "wen/referee-py", "-p", "test_referee_py.py"],
    beforeRun: () => {
      const targetWasm = path.join(wenDir, "target", "wasm32-unknown-unknown", "release", "daoli_kernel_wasm.wasm");
      const distWasm = path.join(wenDir, "web", "dist", "daoli_kernel_wasm.wasm");
      if (!existsSync(targetWasm) && existsSync(distWasm)) {
        mkdirSync(path.dirname(targetWasm), { recursive: true });
        copyFileSync(distWasm, targetWasm);
      }
    },
  },
  {
    // Native Wen layers: 体 (store), 理 (law), 皮 (skin), 证 (referee, with the native corpus e2e),
    // 懂 (understand / recognise / speak over checked terms).
    name: "cargo-test-wen-native-crates",
    cmd: "cargo",
    args: [
      "test",
      "--manifest-path",
      "wen/Cargo.toml",
      "-p",
      "daoli-wen-ti",
      "-p",
      "daoli-wen-li",
      "-p",
      "daoli-wen-skin",
      "-p",
      "daoli-wen-skin-legacy",
      "-p",
      "daoli-wen-probe",
      "-p",
      "daoli-wen-referee",
      "-p",
      "daoli-wen-dong",
    ],
    extraEnv: { RUSTFLAGS: "-D warnings", CARGO_BUILD_JOBS: "2" },
  },
  {
    // Promoted native M0/M2/M3 engine (daoli-wen-m0) and decoupled Lock A micro-kernel (daoli-verdict-wasm).
    name: "cargo-test-daoli-wen-m0-and-verdict",
    cmd: "cargo",
    args: [
      "test",
      "--manifest-path",
      "wen/Cargo.toml",
      "-p",
      "daoli-wen-m0",
      "-p",
      "daoli-verdict-wasm",
    ],
    extraEnv: { RUSTFLAGS: "-D warnings", CARGO_BUILD_JOBS: "2" },
  },
  {
    // Some of these ask the native kernel, so they run after cargo has built wen_m0. Without
    // WEN_M0 they skip those cases.
    name: "writing-handoff",
    cmd: nodeBin,
    args: ["--no-maglev", "--test", "wen/tests/test_writing_phrase.mjs", "wen/tests/test_writing_changes.mjs",
      "wen/tests/test_writing_question.mjs", "wen/tests/test_writing_conditions.mjs", "wen/tests/test_writing_story.mjs", "wen/tests/test_writing_focus.mjs",
      "wen/tests/test_writing_roundtrip.mjs", "wen/tests/test_inquiry_plan.mjs", "wen/tests/test_inquiry_tree.mjs",
      "wen/tests/test_inquiry_fixed.mjs", "wen/tests/test_inquiry_oracle.mjs", "wen/tests/test_inquiry_replay.mjs",
      "wen/tests/test_inquiry_note.mjs", "wen/tests/test_method_record.mjs", "wen/tests/test_method_apply.mjs",
      "wen/tests/test_method_contrast.mjs", "wen/tests/test_method_candidates.mjs", "wen/tests/test_method_words.mjs",
      "wen/tests/test_method_trial.mjs", "wen/tests/test_method_oracle.mjs",
      "wen/tests/test_reason_evidence.mjs", "wen/tests/test_reason_forms.mjs", "wen/tests/test_reason_words.mjs",
      "wen/tests/test_reason_transfer.mjs", "wen/tests/test_reason_discovery.mjs", "wen/tests/test_reason_factor.mjs",
      "wen/tests/test_reason_note.mjs", "wen/tests/test_trace_atoms.mjs", "wen/tests/test_trace_exchange.mjs",
      "wen/tests/test_trace_distinction.mjs", "wen/tests/test_trace_examples.mjs",
      "wen/tests/test_word_actions.mjs", "wen/tests/test_word_basis.mjs",
      "wen/tests/test_word_classes.mjs", "wen/tests/test_word_form.mjs",
      "wen/tests/test_word_sentence.mjs", "wen/tests/test_word_wenz.mjs",
      "wen/tests/test_letter_book.mjs", "wen/tests/test_letter_check.mjs",
      "wen/tests/test_letter_file.mjs", "wen/tests/test_letter_lift.mjs",
      "wen/tests/test_letter_native.mjs", "wen/tests/test_letter_pen.mjs",
      "wen/tests/test_letter_proof.mjs", "wen/tests/test_letter_script.mjs",
      "wen/tests/test_letter_short.mjs", "wen/tests/test_letter_text.mjs",
      "wen/tests/test_across_bridge.mjs", "wen/tests/test_across_file.mjs",
      "wen/tests/test_across_fold.mjs", "wen/tests/test_across_machine.mjs",
      "wen/tests/test_across_reuse.mjs", "wen/tests/test_across_shape.mjs",
      "wen/tests/test_across_slot.mjs", "wen/tests/test_across_world.mjs",
      "wen/tests/test_art_letters.mjs", "wen/tests/test_art_host.mjs"],
    extraEnv: { WEN_M0: path.join(wenDir, "target/debug/wen_m0") },
  },
  {
    // Run after cargo has built this worktree's native wen_m0.
    name: "claim-kernels",
    cmd: nodeBin,
    args: ["--no-maglev", "--test", "--test-concurrency=1",
      "wen/tests/test_claim_lean.mjs", "wen/tests/test_claim_wenz.mjs", "wen/tests/test_choice_wenz.mjs", "wen/tests/test_review_wenz.mjs"],
  },
  {
    name: "take-sharing",
    cmd: py,
    args: ["-B", "-m", "unittest", "discover", "-s", "wen/examples/induction", "-p", "test_take*.py"],
    extraEnv: { WEN_M0: path.join(wenDir, "target/debug/wen_m0") },
  },
  {
    name: "ticket-handoff",
    cmd: py,
    args: ["-B", "-m", "unittest", "wen.examples.induction.test_handoff",
      "wen.examples.induction.test_inspect_reuse", "wen.examples.induction.test_allocation_scope"],
    extraEnv: { WEN_M0: path.join(wenDir, "target/debug/wen_m0") },
  },
  {
    name: "ticket-repair",
    cmd: py,
    args: ["-B", "-m", "unittest", "discover", "-s", "wen/examples/induction", "-p", "test_collision*.py"],
    extraEnv: { WEN_M0: path.join(wenDir, "target/debug/wen_m0") },
  },
  {
    name: "inquiry-opportunity",
    cmd: py,
    args: ["-B", "-m", "unittest", "discover", "-s", "wen/examples/induction", "-p", "test_opportunity*.py"],
    extraEnv: { WEN_M0: path.join(wenDir, "target/debug/wen_m0") },
  },
  {
    // Who consumes each Wen artefact (KERNEL-0-PLAN step 0.3): fails if an artefact some consumer
    // uses is reported unused, or if a check registered outside these gates lost a file.
    name: "retirement-inventory",
    cmd: py,
    args: [
      "-B",
      "-O",
      "wen/scripts/retirement_inventory.py",
      "--check",
      "--oracles",
      "wen/spec/gate_oracles.json",
      "--with-tests",
    ],
  },
  {
    // Wen <-> Dao bridges: regenerate the native export (cargo), compile the bridges against the
    // built formal/ Dao library read-only (Lean), compare the committed ledger.
    name: "wen-bridges-verify",
    cmd: py,
    args: ["-B", "-O", "wen/bridges/verify_bridges.py", "--check", "--require-fresh"],
    extraEnv: { RUSTFLAGS: "-D warnings", CARGO_BUILD_JOBS: "2", LEAN_NUM_THREADS: "1" },
  },
  {
    // Live native General Wen WASM & Lock A micro-kernel Rust unit tests.
    name: "native_wasm_cargo",
    cmd: "cargo",
    args: [
      "test",
      "--manifest-path",
      "wen/Cargo.toml",
      "-p",
      "daoli-wen-native-wasm",
      "-p",
      "daoli-verdict-wasm",
    ],
    extraEnv: { RUSTFLAGS: "-D warnings", CARGO_BUILD_JOBS: "2" },
  },
  {
    // General .gwen <-> Dao bridges (59 bridges across 18 files).
    name: "general_bridges",
    cmd: py,
    args: ["-B", "-O", "wen/bridges/general/verify_general_bridges.py", "--check", "--require-fresh"],
    extraEnv: { CARGO_BUILD_JOBS: "2", LEAN_NUM_THREADS: "1" },
  },
  {
    // The generator of those bridges: committed files reproduce, and cheating specs are refused.
    name: "general_bridge_synthesizer",
    cmd: py,
    args: ["-B", "-O", "wen/bridges/general/test_synth_bridge.py"],
    extraEnv: { LEAN_NUM_THREADS: "1" },
  },
  {
    // 36-case Lean <-> Rust XingUnifiedMeta shared-vector parity harness.
    name: "xing_parity",
    cmd: py,
    args: ["-B", "-O", "wen/scripts/check_xing_lean_rust_parity.py"],
    extraEnv: { CARGO_BUILD_JOBS: "2", LEAN_NUM_THREADS: "1" },
  },
  {
    // Permanent static guardrails unit tests for wen/scripts/cutover_verify.py.
    name: "cutover_guards",
    cmd: py,
    args: ["-B", "-O", "-m", "unittest", "wen/tests/test_cutover_verify_guards.py"],
  },
];

if (listOnly) {
  for (const step of steps) console.log(step.name);
  process.exit(0);
}
const unknown = [...only].filter((name) => !steps.some((step) => step.name === name));
if (unknown.length > 0 || (onlyGiven && only.size === 0)) {
  console.error(
    unknown.length > 0 ? `[FAIL] --only: unknown gate(s): ${unknown.join(", ")}` : "[FAIL] --only needs a gate name"
  );
  console.error(`Gates: ${steps.map((step) => step.name).join(", ")}`);
  process.exit(2);
}
const selected = onlyGiven ? steps.filter((step) => only.has(step.name)) : steps;

let passed = 0;
let skipped = 0;
const t0All = Date.now();

console.log(
  onlyGiven
    ? `=== Wen 4.0 selected gates: ${selected.length} of ${steps.length} (not a full run) ===`
    : `=== Wen 4.0 Full-Stack Acceptance Suite (${steps.length} gates) ===`
);

for (const step of selected) {
  if (step.skipIf && step.skipIf()) {
    skipped += 1;
    console.log(`[SKIP] ${step.name}`);
    continue;
  }
  if (step.extraEnv?.WEN_M0 && !existsSync(step.extraEnv.WEN_M0)) {
    console.error(`[FAIL] ${step.name}: build this worktree's wen_m0 first (cargo-test-daoli-wen-m0-and-verdict)`);
    process.exit(1);
  }
  if (step.beforeRun) {
    step.beforeRun();
  }
  const t0 = Date.now();
  const res = spawnSync(step.cmd, step.args, {
    cwd: repoRoot,
    env: buildEnv(step.extraEnv || {}),
    encoding: "utf-8",
    stdio: "pipe",
  });
  const ms = Date.now() - t0;
  const skips = skippedTests(`${res.stdout ?? ""}\n${res.stderr ?? ""}`);
  if (res.status !== 0 || skips > 0) {
    const why = res.status !== 0 ? `exit=${res.status}` : `${skips} skipped test(s)`;
    console.error(`[FAIL] ${step.name} (${ms} ms, ${why})`);
    if (res.stdout) process.stderr.write(res.stdout);
    if (res.stderr) process.stderr.write(res.stderr);
    process.exit(res.status || 1);
  }
  passed += 1;
  console.log(`[PASS] ${step.name.padEnd(32)} (${ms} ms)`);
}

const totalMs = Date.now() - t0All;
console.log(
  onlyGiven
    ? `[SELECTED PASS] run_wen4_all.mjs | passed=${passed} skipped=${skipped} failed=0 of ${steps.length} gates | total=${totalMs} ms | not a full run`
    : `[ALL PASS] run_wen4_all.mjs | passed=${passed} skipped=${skipped} failed=0 | total=${totalMs} ms`
);
