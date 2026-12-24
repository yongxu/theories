#!/usr/bin/env node
/**
 * Unified one-command verification runner for `daoli-wasm` (Phase 4A + Phase 4B),
 * with incremental (`--changed-from`, `--changed-files`), selective (`--only`),
 * two-tier (`--tier inner|seal|all`), and dry-run planning (`--plan`) modes.
 */
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { copyFileSync, existsSync, mkdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const daoliWasmDir = path.resolve(__dirname, "..");
const repoRoot = path.resolve(daoliWasmDir, "..");
const wenDirRel = path.relative(repoRoot, daoliWasmDir).split(path.sep).join("/") || "daoli-wasm";
const wenRel = (sub) => `${wenDirRel}/${sub}`;
const empiricalRuntimeRel = existsSync(path.join(repoRoot, "empirical/guarded-alignment-runtime"))
  ? "empirical/guarded-alignment-runtime"
  : "experiments/guarded-alignment-runtime";

const cargoBin = path.join(process.env.HOME || "", ".cargo/bin");
const env = {
  ...process.env,
  PATH: `${cargoBin}:${process.env.PATH || ""}`,
  CARGO_BUILD_JOBS: "2",
  PYTHONDONTWRITEBYTECODE: "1",
};

const nodeBin = process.execPath;
// Node 23.11.0 (macOS arm64) hits an intermittent V8 Maglev deadlock between
// MaglevCodeGenerator::BuildCodeObject and NodePlatform::DrainTasks on tight
// WASM bytecode scanners + async WebAssembly.compile (verified via /usr/bin/sample;
// 0/80 hangs with --no-maglev).
const nodeFlags = process.versions.node.startsWith("23.") ? ["--no-maglev"] : [];
const p3f01Rel = "daoli/prc_cases/phase3_fresh/p3f01.json";
const hasSiblingPrc1 =
  existsSync(path.join(repoRoot, p3f01Rel)) ||
  existsSync(path.join(path.dirname(repoRoot), "prc1-compiler", p3f01Rel));

const ALL_CRATES = [
  "daoli-kernel",
  "daoli-kernel-wasm",
  "daoli-spec",
  "daoli-core",
  "daoli-core-wasm",
  "daoli-stage0",
  "daoli-stage0-wasm",
  "daoli-elab",
  "daoli-elab-wasm",
  "daoli-goal",
  "daoli-smt",
  "daoli-smt-wasm",
  "daoli-cgg",
  "daoli-cgg-wasm",
];

const WASM_PACKAGE_BY_BIN = new Map([
  ["daoli_kernel_wasm", "daoli-kernel-wasm"],
  ["daoli_core_wasm", "daoli-core-wasm"],
  ["daoli_stage0_wasm", "daoli-stage0-wasm"],
  ["daoli_elab_wasm", "daoli-elab-wasm"],
  ["daoli_smt_wasm", "daoli-smt-wasm"],
  ["daoli_cgg_wasm", "daoli-cgg-wasm"],
]);

const ALL_WASMS = [...WASM_PACKAGE_BY_BIN.keys()];

const STAGE_CATALOG = [
  { id: "1", tags: ["rust"], sealOnly: false },
  { id: "2", tags: ["wasm"], sealOnly: false },
  { id: "2b", tags: ["wasm"], sealOnly: false },
  { id: "3", tags: ["kernel"], sealOnly: false },
  { id: "4", tags: ["kernel", "lean"], sealOnly: true },
  { id: "5", tags: ["core", "stage0", "referee"], sealOnly: false },
  { id: "6", tags: ["core", "lean"], sealOnly: true },
  { id: "7", tags: ["core"], sealOnly: false },
  { id: "8", tags: ["stage0"], sealOnly: false },
  { id: "9", tags: ["stage0"], sealOnly: false },
  { id: "10", tags: ["stage0", "lean"], sealOnly: true },
  { id: "11", tags: ["stage0", "lean"], sealOnly: true },
  { id: "12", tags: ["elab"], sealOnly: false },
  { id: "13", tags: ["elab", "lean"], sealOnly: true },
  { id: "14", tags: ["smt"], sealOnly: false },
  { id: "15", tags: ["smt", "lean"], sealOnly: true },
  { id: "16", tags: ["lean", "core"], sealOnly: true },
  { id: "17", tags: ["referee", "core"], sealOnly: false },
  { id: "18", tags: ["referee"], sealOnly: false },
  { id: "19", tags: ["hygiene"], sealOnly: true },
  { id: "20", tags: ["bridge"], sealOnly: false },
  { id: "21", tags: ["cgg"], sealOnly: false },
  { id: "21b", tags: ["cgg"], sealOnly: false },
  { id: "22", tags: ["stage0", "elab", "smt", "web", "cgg"], sealOnly: false },
  { id: "23", tags: ["kernel", "lean"], sealOnly: true },
  { id: "24", tags: ["wen6", "elab", "kernel"], sealOnly: false },
  { id: "25", tags: ["wen6", "lean"], sealOnly: true },
];
const ALL_STAGE_IDS = STAGE_CATALOG.map((s) => s.id);
const STAGE_MAP = new Map(STAGE_CATALOG.map((s) => [s.id, s]));

const TAG_CRATES = {
  kernel: ["daoli-kernel", "daoli-kernel-wasm"],
  core: ["daoli-core", "daoli-core-wasm"],
  stage0: ["daoli-stage0", "daoli-stage0-wasm"],
  elab: ["daoli-goal", "daoli-elab", "daoli-elab-wasm"],
  goal: ["daoli-goal", "daoli-elab", "daoli-elab-wasm"],
  smt: ["daoli-smt", "daoli-smt-wasm"],
  cgg: ["daoli-cgg", "daoli-cgg-wasm"],
};

const TAG_WASMS = {
  kernel: ["daoli_kernel_wasm"],
  core: ["daoli_core_wasm"],
  stage0: ["daoli_stage0_wasm"],
  elab: ["daoli_elab_wasm"],
  smt: ["daoli_smt_wasm"],
  cgg: ["daoli_cgg_wasm"],
};

function parseCli(argv) {
  const opts = {
    plan: false,
    changedFrom: null,
    changedFiles: [],
    only: [],
    tier: "all",
  };
  const splitList = (raw) =>
    raw
      .split(",")
      .map((s) => s.trim())
      .filter(Boolean);

  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === "--plan") {
      opts.plan = true;
    } else if (a === "--changed-from") {
      opts.changedFrom = argv[++i];
      if (!opts.changedFrom) throw new Error("--changed-from requires a revision");
    } else if (a === "--changed-files") {
      const val = argv[++i];
      if (val === undefined) throw new Error("--changed-files requires a path list");
      opts.changedFiles.push(...splitList(val));
    } else if (a === "--only") {
      const val = argv[++i];
      if (!val) throw new Error("--only requires a stage id or tag");
      opts.only.push(...splitList(val));
    } else if (a === "--tier") {
      opts.tier = argv[++i];
      if (!["inner", "seal", "all"].includes(opts.tier)) {
        throw new Error(`--tier must be inner, seal, or all (got ${opts.tier})`);
      }
    } else {
      throw new Error(`Unknown flag: ${a}`);
    }
  }
  return opts;
}

function gitChangedFiles(baseRev) {
  const out = new Set();
  const diffOut = execFileSync(
    "git",
    ["diff", "--name-only", `${baseRev}...HEAD`],
    { cwd: repoRoot, env, encoding: "utf8" },
  );
  for (const line of diffOut.split(/\r?\n/)) {
    const trimmed = line.trim();
    if (trimmed) out.add(trimmed);
  }
  const stOut = execFileSync(
    "git",
    ["status", "--porcelain", "--untracked-files=all"],
    { cwd: repoRoot, env, encoding: "utf8" },
  );
  for (const line of stOut.split(/\r?\n/)) {
    if (!line || line.length < 4) continue;
    let p = line.slice(3).trim();
    if (p.includes(" -> ")) p = p.split(" -> ").pop().trim();
    if (p) out.add(p);
  }
  return [...out].sort();
}

function computePlan(opts) {
  let changedFiles = [...new Set(opts.changedFiles.map((f) => f.replace(/^\.\//, "")))].sort();
  let mode = "full";
  if (opts.changedFrom) {
    mode = "changed-from";
    changedFiles = [...new Set([...changedFiles, ...gitChangedFiles(opts.changedFrom)])].sort();
  } else if (opts.changedFiles.length > 0) {
    mode = "changed-files";
  }

  let selectedStages = new Set();
  let selectedCrates = new Set();
  let selectedWasms = new Set();

  const addAll = () => {
    for (const id of ALL_STAGE_IDS) selectedStages.add(id);
    for (const c of ALL_CRATES) selectedCrates.add(c);
    for (const w of ALL_WASMS) selectedWasms.add(w);
  };

  if (mode === "full") {
    addAll();
  } else {
    const addBuild = (crateList, wasmList, stageList) => {
      selectedStages.add("1");
      selectedStages.add("2");
      selectedStages.add("2b");
      for (const c of crateList) selectedCrates.add(c);
      for (const w of wasmList) selectedWasms.add(w);
      for (const s of stageList) selectedStages.add(s);
    };

    for (const rawFile of changedFiles) {
      const f = rawFile.replace(/^wen\//, "daoli-wasm/");
      if (
        f === "daoli-wasm/Cargo.toml" ||
        f === "daoli-wasm/Cargo.lock" ||
        f === "daoli-wasm/tests/run_all.mjs" ||
        f.startsWith("daoli-wasm/crates/daoli-kernel/") ||
        f.startsWith("daoli-wasm/crates/daoli-kernel-wasm/")
      ) {
        addAll();
      } else if (
        f.startsWith("daoli-wasm/crates/daoli-spec/") ||
        rawFile.startsWith("wen/spec/") ||
        f.startsWith("spec/") ||
        f === "tools/daoli_spec_gen.py"
      ) {
        addBuild(
          ["daoli-spec", ...TAG_CRATES.elab, ...TAG_CRATES.cgg],
          [...TAG_WASMS.elab, ...TAG_WASMS.cgg],
          ["12", "13", "21", "21b", "22"],
        );
      } else if (
        f.startsWith("daoli-wasm/crates/daoli-core/") ||
        f.startsWith("daoli-wasm/crates/daoli-core-wasm/")
      ) {
        addBuild(
          [
            ...TAG_CRATES.core,
            ...TAG_CRATES.stage0,
            ...TAG_CRATES.elab,
            ...TAG_CRATES.smt,
            ...TAG_CRATES.cgg,
          ],
          [
            ...TAG_WASMS.core,
            ...TAG_WASMS.stage0,
            ...TAG_WASMS.elab,
            ...TAG_WASMS.smt,
            ...TAG_WASMS.cgg,
          ],
          ["5", "6", "7", "8", "9", "10", "11", "12", "13", "14", "15", "16", "17", "18", "19", "20", "21", "21b", "22"],
        );
      } else if (
        f.startsWith("daoli-wasm/crates/daoli-stage0/") ||
        f.startsWith("daoli-wasm/crates/daoli-stage0-wasm/") ||
        f === "daoli-wasm/tests/test_stage0_wasm.mjs" ||
        f === "daoli-wasm/tests/test_bootstrap_phase4b.mjs" ||
        f === "daoli-wasm/tests/test_phase4b_proofs.mjs"
      ) {
        addBuild(TAG_CRATES.stage0, TAG_WASMS.stage0, ["8", "9", "10", "11", "22"]);
      } else if (
        f.startsWith("daoli-wasm/crates/daoli-goal/") ||
        f.startsWith("daoli-wasm/crates/daoli-elab/") ||
        f.startsWith("daoli-wasm/crates/daoli-elab-wasm/")
      ) {
        addBuild(["daoli-goal", ...TAG_CRATES.elab], TAG_WASMS.elab, ["12", "13", "22", "24", "25"]);
      } else if (f === "daoli-wasm/tests/test_elab_wasm.mjs") {
        addBuild(["daoli-goal", ...TAG_CRATES.elab], TAG_WASMS.elab, ["12", "13", "22"]);
      } else if (
        f.startsWith("daoli-wasm/crates/daoli-smt/") ||
        f.startsWith("daoli-wasm/crates/daoli-smt-wasm/") ||
        f === "daoli-wasm/tests/test_smt_situationality.mjs"
      ) {
        addBuild(
          [...TAG_CRATES.smt, ...TAG_CRATES.cgg],
          [...TAG_WASMS.smt, ...TAG_WASMS.cgg],
          ["14", "15", "21", "21b", "22"],
        );
      } else if (
        f === "daoli/semantic_compiler/ideal_wen_bridge.py" ||
        f === "daoli/semantic_compiler/tests/test_ideal_wen_bridge.py"
      ) {
        selectedStages.add("24");
      } else if (
        f.startsWith("daoli-wasm/cgg/") ||
        f === "experiments/guarded-alignment-runtime/tests/test_cgg.py" ||
        f === "empirical/guarded-alignment-runtime/tests/test_cgg.py" ||
        f.startsWith("experiments/guarded-alignment-runtime/guarded_alignment/cgg") ||
        f.startsWith("empirical/guarded-alignment-runtime/guarded_alignment/cgg") ||
        f.startsWith("daoli/semantic_compiler/") ||
        f.startsWith("mirror/") ||
        f === "daoli/canonical_lexicon.py" ||
        f === "daoli/zh_grammar.py" ||
        f === "daoli/unified_compiler.py" ||
        f === "daoli/cgg_golden_v1.json" ||
        f === "daoli/wasm_dispatch.py"
      ) {
        addBuild(TAG_CRATES.cgg, TAG_WASMS.cgg, ["21", "21b", "22"]);
      } else if (
        f === "daoli-wasm/tests/test_web_ide_v1.mjs" ||
        f === "daoli-wasm/tests/test_web_ide_v2.mjs" ||
        f.startsWith("daoli-wasm/web/")
      ) {
        selectedStages.add("22");
        if (f.startsWith("daoli-wasm/web/")) selectedStages.add("24");
      } else if (
        f === "daoli-wasm/tests/test_web_ide_wen3.mjs" ||
        f === "daoli-wasm/tests/test_wen3_repl.mjs" ||
        f === "daoli-wasm/scripts/wen3_repl.mjs"
      ) {
        selectedStages.add("24");
      } else if (f.startsWith("daoli-wasm/runtime/")) {
        selectedStages.add("8");
        selectedStages.add("22");
      } else if (f === "daoli-wasm/tests/test_kernel_wasm.mjs") {
        addBuild(TAG_CRATES.kernel, TAG_WASMS.kernel, ["3", "4"]);
      } else if (f.startsWith("daoli-wasm/referee-py/") || f === "daoli-wasm/tests/test_referee_py.mjs") {
        selectedStages.add("17");
        selectedStages.add("18");
      } else if (f.startsWith("daoli-wasm/bridge/")) {
        selectedStages.add("20");
      } else if (f === "daoli-wasm/tests/diff_harness.mjs") {
        selectedStages.add("5");
      } else if (f === "daoli-wasm/tests/test_fb4_live_trace.mjs") {
        selectedStages.add("7");
      } else if (f === "daoli-wasm/scripts/verify_lean4_zero_axiom.py") {
        selectedStages.add("4");
      } else if (f === "daoli-wasm/scripts/verify_step4_lean.py") {
        selectedStages.add("6");
      } else if (f === "daoli-wasm/scripts/verify_phase4b_proofs.py") {
        selectedStages.add("11");
      } else if (f === "daoli-wasm/scripts/verify_elab_lean.py") {
        selectedStages.add("13");
      } else if (f === "daoli-wasm/scripts/verify_smt_lean.py") {
        selectedStages.add("15");
      } else if (f === "daoli-wasm/scripts/verify_op_sim.py") {
        selectedStages.add("16");
      } else if (
        f === "daoli-wasm/proofs/KernelSoundness.lean" ||
        f === "daoli-wasm/scripts/verify_kernel_soundness.py" ||
        f === "daoli-wasm/tests/test_kernel_soundness_cross.mjs"
      ) {
        selectedStages.add("23");
      } else if (
        f.startsWith("daoli-wasm/wen-kernel/") ||
        f.startsWith("daoli-wasm/wen-becoming/") ||
        f.startsWith("daoli-wasm/wen-meta/") ||
        f.startsWith("daoli-wasm/wen-core/") ||
        f.startsWith("daoli-wasm/wen-ideal/") ||
        f.startsWith("daoli-wasm/wen-li/") ||
        f.startsWith("daoli-wasm/wen-equivalence/") ||
        ((f.startsWith("daoli-wasm/tests/test_wen6_") ||
          f.startsWith("daoli-wasm/tests/test_wen7_") ||
          f.startsWith("daoli-wasm/tests/test_wen8_") ||
          f.startsWith("daoli-wasm/tests/test_wen9_")) &&
          f.endsWith(".mjs"))
      ) {
        selectedStages.add("24");
        selectedStages.add("25");
      } else if (f.startsWith("daoli-wasm/")) {
        // Safe conservative fallback for unmapped files inside daoli-wasm/.
        addAll();
      }
    }
  }

  if (opts.only.length > 0) {
    mode = opts.changedFrom || opts.changedFiles.length > 0 ? `${mode}+only` : "only";
    const explicitStages = new Set();
    const explicitCrates = new Set();
    const explicitWasms = new Set();
    for (const token of opts.only) {
      if (STAGE_MAP.has(token)) {
        explicitStages.add(token);
      } else {
        const matched = STAGE_CATALOG.filter((s) => s.tags.includes(token));
        if (matched.length === 0) {
          throw new Error(`Unknown --only target or tag: ${token}`);
        }
        for (const s of matched) explicitStages.add(s.id);
        if (TAG_CRATES[token]) {
          explicitStages.add("1");
          explicitStages.add("2");
          explicitStages.add("2b");
          for (const c of TAG_CRATES[token]) explicitCrates.add(c);
          for (const w of TAG_WASMS[token]) explicitWasms.add(w);
        }
      }
    }
    selectedStages = new Set([...selectedStages].filter((s) => explicitStages.has(s)));
    if (explicitCrates.size > 0) {
      selectedCrates = new Set([...selectedCrates].filter((c) => explicitCrates.has(c)));
      selectedWasms = new Set([...selectedWasms].filter((w) => explicitWasms.has(w)));
    }
  }

  if (opts.tier === "inner") {
    for (const s of STAGE_CATALOG) {
      if (s.sealOnly) selectedStages.delete(s.id);
    }
  }

  if (selectedWasms.size === 0) {
    selectedStages.delete("2");
    selectedStages.delete("2b");
  }
  if (selectedCrates.size === 0) {
    selectedStages.delete("1");
  }

  const orderedSelected = ALL_STAGE_IDS.filter((id) => selectedStages.has(id));
  const orderedSkipped = ALL_STAGE_IDS.filter((id) => !selectedStages.has(id));
  const orderedCrates = ALL_CRATES.filter((c) => selectedCrates.has(c));
  const orderedWasms = ALL_WASMS.filter((w) => selectedWasms.has(w));

  return {
    mode,
    tier: opts.tier,
    only: opts.only,
    changed_files: changedFiles,
    selected_stages: orderedSelected,
    skipped_stages: orderedSkipped,
    cargo_test_crates: orderedCrates,
    wasm_targets: orderedWasms,
  };
}

const cli = parseCli(process.argv.slice(2));
const plan = computePlan(cli);

if (cli.plan) {
  console.log(JSON.stringify(plan, null, 2));
  process.exit(0);
}

const activeStages = new Set(plan.selected_stages);
if (activeStages.size === 0) {
  console.log("No affected daoli-wasm stages for the requested filter; exiting cleanly.");
  process.exit(0);
}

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

const fullCrateSet = plan.cargo_test_crates.length === ALL_CRATES.length;

if (activeStages.has("1")) {
  const pkgFlags = fullCrateSet
    ? ["--workspace"]
    : plan.cargo_test_crates.flatMap((c) => ["-p", c]);
  const crateDesc = fullCrateSet
    ? "13 crates, 0 external deps"
    : `${plan.cargo_test_crates.length} crate(s): ${plan.cargo_test_crates.join(", ")}`;
  if (hasSiblingPrc1) {
    run(`1. Rust workspace tests (${crateDesc})`, "cargo", [
      "test",
      "--manifest-path",
      wenRel("Cargo.toml"),
      ...pkgFlags,
      "--no-fail-fast",
    ]);
  } else {
    const skipNote =
      "prc1_all_67_and_manifest (sibling prc1-compiler corpus absent in this checkout)";
    skippedSiblingChecks.push(`Stage 1: ${skipNote}`);
    run(
      `1. Rust workspace tests (${crateDesc}; skipping prc1_all_67_and_manifest)`,
      "cargo",
      [
        "test",
        "--manifest-path",
        wenRel("Cargo.toml"),
        ...pkgFlags,
        "--no-fail-fast",
        "--",
        "--skip",
        "prc1_all_67_and_manifest",
      ],
    );
  }
}

if (activeStages.has("2")) {
  const wasmPkgArgs = plan.wasm_targets.flatMap((w) => [
    "-p",
    WASM_PACKAGE_BY_BIN.get(w),
  ]);
  run(
    `2. Build ${plan.wasm_targets.length} zero-WASI release WASM artifact(s)`,
    "cargo",
    [
      "build",
      "--manifest-path",
      wenRel("Cargo.toml"),
      "--release",
      "--target",
      "wasm32-unknown-unknown",
      ...wasmPkgArgs,
    ],
  );
}

if (activeStages.has("2b")) {
  console.log(
    `\n=== 2b. Verify 0 imports + 0 floats on ${plan.wasm_targets.length} release WASM(s) ===`,
  );
  for (const name of plan.wasm_targets) {
    verifyZeroImportZeroFloatWasm(name);
  }
}

if (activeStages.has("3")) {
  run("3. Node 23 Kernel WASM K-ATK gate", nodeBin, [
    ...nodeFlags,
    wenRel("tests/test_kernel_wasm.mjs"),
  ]);
}
if (activeStages.has("4")) {
  run("4. Lean 4.30 K-ATK-12 zero-axiom gate", "python3", [
    "-B",
    wenRel("scripts/verify_lean4_zero_axiom.py"),
  ]);
}
if (activeStages.has("5")) {
  if (hasSiblingPrc1) {
    run("5. Node 23 Stage -1 differential harness (PRC1+PRC2+PRC3+FB4+dcert)", nodeBin, [
      ...nodeFlags,
      wenRel("tests/diff_harness.mjs"),
    ]);
  } else {
    const skipNote = `diff_harness.mjs (sibling prc1-compiler corpus ${p3f01Rel} absent in this checkout)`;
    console.log(`\n=== 5. Node 23 Stage -1 differential harness ===`);
    console.log(`SKIPPED: ${skipNote}`);
    skippedSiblingChecks.push(`Stage 5: ${skipNote}`);
  }
}
if (activeStages.has("6")) {
  run("6. Lean 4.30 Step 4 finite refutation zero-axiom gate", "python3", [
    "-B",
    wenRel("scripts/verify_step4_lean.py"),
  ]);
}
if (activeStages.has("7")) {
  run("7. Node 23 Live landed FB4 RLHF lab trace replay", nodeBin, [
    ...nodeFlags,
    wenRel("tests/test_fb4_live_trace.mjs"),
  ]);
}
if (activeStages.has("8")) {
  run("8. Node 23 Stage 0 WASM compiler & K-ATK-14/playground suite", nodeBin, [
    ...nodeFlags,
    wenRel("tests/test_stage0_wasm.mjs"),
  ]);
}
if (activeStages.has("9")) {
  run("9. Node 23 Phase 4B 3-stage bit-exact self-hosting & K-ATK-15 gate", nodeBin, [
    ...nodeFlags,
    wenRel("tests/test_bootstrap_phase4b.mjs"),
  ]);
}
if (activeStages.has("10")) {
  run("10. Node 23 Phase 4B Dual-Referee compiler proof certificates", nodeBin, [
    ...nodeFlags,
    wenRel("tests/test_phase4b_proofs.mjs"),
  ]);
}
if (activeStages.has("11")) {
  run("11. Lean 4.30 Phase 4B 3-theorem zero-axiom & oracle verification", "python3", [
    "-B",
    wenRel("scripts/verify_phase4b_proofs.py"),
  ]);
}
if (activeStages.has("12")) {
  run("12. Node 23 Tri-Surface Elaborator & LCF Tactic WASM gate", nodeBin, [
    ...nodeFlags,
    wenRel("tests/test_elab_wasm.mjs"),
  ]);
}
if (activeStages.has("13")) {
  run("13. Lean 4.30 Tri-Surface Elaborator zero-axiom & oracle verification", "python3", [
    "-B",
    wenRel("scripts/verify_elab_lean.py"),
  ]);
}
if (activeStages.has("14")) {
  run("14. Node 23 SMT Unbounded Situationality & Turn-Seam WASM gate", nodeBin, [
    ...nodeFlags,
    wenRel("tests/test_smt_situationality.mjs"),
  ]);
}
if (activeStages.has("15")) {
  run("15. Lean 4.30 SMT Witness & Farkas zero-axiom verification", "python3", [
    "-B",
    wenRel("scripts/verify_smt_lean.py"),
  ]);
}
if (activeStages.has("16")) {
  run("16. Lean 4.30 CompCert-lite Operational Simulation zero-axiom verification", "python3", [
    "-B",
    wenRel("scripts/verify_op_sim.py"),
  ]);
}
if (activeStages.has("17")) {
  run("17. Node 23 Python 3rd dcert referee differential gate", nodeBin, [
    ...nodeFlags,
    wenRel("tests/test_referee_py.mjs"),
  ]);
}
if (activeStages.has("18")) {
  run("18. Python 3rd dcert referee unit tests (referee-py)", "python3", [
    "-B",
    "-O",
    "-m",
    "unittest",
    "discover",
    "-s",
    wenRel("referee-py"),
    "-p",
    "test_*.py",
    "-v",
  ]);
}

let hygienePassed = true;
if (activeStages.has("19")) {
  console.log("\n=== 19. Repository hygiene checks (board + lean manifest sync) ===");
  // Both checks are read-only. Preserve each verdict even when the landing queue is occupied.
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
}

if (activeStages.has("20")) {
  if (hasSiblingPrc1) {
    run("20. Python WASM bridge & Dual-Projection Front-Door (bridge/test_*.py)", "python3", [
      "-B", "-O", "-m", "unittest", "discover", "-s", wenRel("bridge"), "-p", "test_*.py", "-v",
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
          `suite = unittest.defaultTestLoader.discover(${JSON.stringify(wenRel("bridge"))}, pattern="test_*.py")`,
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
}

if (activeStages.has("21")) {
  run("21. CGG v3.1 WASM & differential parity gate", nodeBin, [
    ...nodeFlags,
    wenRel("cgg/test_cgg_wasm.mjs"),
  ]);
}
if (activeStages.has("21") || activeStages.has("21b")) {
  const cggWasmSrc = path.join(
    daoliWasmDir,
    "target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm",
  );
  const cggWasmMirror = path.join(
    daoliWasmDir,
    "cgg/target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm",
  );
  if (existsSync(cggWasmSrc)) {
    mkdirSync(path.dirname(cggWasmMirror), { recursive: true });
    copyFileSync(cggWasmSrc, cggWasmMirror);
  }
}
if (activeStages.has("21b")) {
  const guardedRuntimeDir = path.join(repoRoot, empiricalRuntimeRel);
  run(
    "21b. CGG v3.1 Python vs WASM differential tests (test_cgg.py)",
    "python3",
    ["-B", "-O", "-m", "unittest", `${empiricalRuntimeRel}/tests/test_cgg.py`],
    repoRoot,
    {
      PYTHONPATH: process.env.PYTHONPATH
        ? `${guardedRuntimeDir}:${process.env.PYTHONPATH}`
        : guardedRuntimeDir,
    },
  );
}

if (activeStages.has("22")) {
  run("22. Node 23 PRC6 Offline Browser IDE v1 & Stage 2 100% parity gate", nodeBin, [
    ...nodeFlags,
    wenRel("tests/test_web_ide_v1.mjs"),
  ]);
  run("22b. Node 23 PRC10 Offline Browser IDE v2 gate", nodeBin, [
    ...nodeFlags,
    wenRel("tests/test_web_ide_v2.mjs"),
  ]);
  run("22c. Node 23 shared daoli_host runtime gate", nodeBin, [
    ...nodeFlags,
    wenRel("runtime/test_daoli_host.mjs"),
  ]);
}

if (activeStages.has("23")) {
  run("23. KernelSoundness 0-axiom Lean + 3-referee cross-verification", "python3", [
    "-B",
    "-O",
    wenRel("scripts/verify_kernel_soundness.py"),
  ]);
  run("23b. 3-referee differential suite (WASM x referee-py x Lean)", nodeBin, [
    ...nodeFlags,
    wenRel("tests/test_kernel_soundness_cross.mjs"),
  ]);
}

if (activeStages.has("24")) {
  const wen6InnerEnv = { EXACT_LEAN: "0" };
  run(
    "24a. WEN6 M1 unified Classical Wen frontend & relevance erasure",
    nodeBin,
    [...nodeFlags, wenRel("tests/test_wen6_m1_unify_front.mjs")],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24b. WEN6 Wave 2 compression & 128 MiB arena gate",
    nodeBin,
    [...nodeFlags, wenRel("tests/test_wen6_w2_compress.mjs")],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24c. WEN6 L3 wen-kernel.wasm vs frozen daoli_kernel_wasm.wasm differential gate",
    nodeBin,
    [...nodeFlags, wenRel("history/wen3-archive/wen-kernel/test_wen_kernel_diff.mjs")],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24d. WEN6 L3 real-corpus differential & K-ATK-15 gate",
    nodeBin,
    [...nodeFlags, wenRel("history/wen3-archive/wen-kernel/test_wen_kernel_corpus_diff.mjs")],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24e. WEN6 M2a Becoming Firewall + Modal static/WASM gate (--no-lean)",
    "python3",
    ["-B", "-O", wenRel("wen-becoming/verify_m2a.py"), "--no-lean"],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24f. WEN6 M2b Becoming 4-pillar + Viability static/WASM gate (--no-lean)",
    "python3",
    ["-B", "-O", wenRel("wen-becoming/verify_m2b.py"), "--no-lean"],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24g. WEN6 M2c Becoming FiniteCounting + EvaluativeIndependence static/WASM gate (--no-lean)",
    "python3",
    ["-B", "-O", wenRel("wen-becoming/verify_m2c.py"), "--no-lean"],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24h. WEN6 M4 Wall-4 stratified wen-meta static/WASM gate (--no-lean)",
    "python3",
    ["-B", "-O", wenRel("wen-meta/verify_m4.py"), "--no-lean"],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24i. WEN6 WenEquivalence standalone static audit (--no-lean)",
    "python3",
    ["-B", "-O", wenRel("wen-equivalence/check_wen_equivalence.py"), "--no-lean"],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24j. WEN3 Unified Dual-Mirror Web IDE E2E (test_web_ide_wen3.mjs)",
    nodeBin,
    [...nodeFlags, wenRel("tests/test_web_ide_wen3.mjs")],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24k. WEN3 Interactive Dual-Mirror REPL & M5 19-module audit (test_wen3_repl.mjs)",
    nodeBin,
    [...nodeFlags, wenRel("tests/test_wen3_repl.mjs")],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24l. WEN7 Multi-module daoli-goal & cone pruning gate (test_wen7_module_graph_goal.mjs)",
    nodeBin,
    [...nodeFlags, wenRel("tests/test_wen7_module_graph_goal.mjs")],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24m. WEN7 Four-Pillar Generative Core & 220-bridge static/WASM gate (--no-lean)",
    "python3",
    ["-B", "-O", wenRel("wen-core/verify_wen_core.py"), "--no-lean"],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24n. WEN8 Ideal Wen omission, B0 automation, E-OPEN-LOCUS & dual-kernel essays (test_wen8_ideal_omission.mjs)",
    nodeBin,
    [...nodeFlags, wenRel("tests/test_wen8_ideal_omission.mjs")],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24o. WEN8 Structural AST/DAG MDL compressor & verified online learner (test_mdl_compressor.py)",
    "python3",
    ["-B", "-O", "-W", "error", "-m", "unittest", "discover", "-s", wenRel("wen-ideal"), "-p", "test_*.py", "-v"],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24p. WEN8 Natural-to-Strict Ideal Wen bridge & 4 safety gates (test_ideal_wen_bridge.py)",
    "python3",
    ["-B", "-O", "-W", "error", "-m", "unittest", "daoli.semantic_compiler.tests.test_ideal_wen_bridge", "-v"],
    repoRoot,
    { ...wen6InnerEnv, PYTHONPATH: repoRoot },
  );
  run(
    "24q. WEN8 P4 SeamLoop open-growth & B0 surface mapping static/WASM gate (--no-lean)",
    "python3",
    ["-B", "-O", wenRel("wen-ideal/verify_open_growth.py"), "--no-lean"],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24r. WEN8/WEN9 Six zero-noise showcase essays static/WASM gate (--no-lean)",
    "python3",
    ["-B", "-O", wenRel("wen-ideal/verify_ideal_essays.py"), "--no-lean"],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24s. WEN9 Wave 2 sugar, op5/op6 >32 MiB budget ceiling, & 归图 registry gate",
    nodeBin,
    [...nodeFlags, wenRel("tests/test_wen9_budget_and_guitu.mjs")],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24t. WEN9 Wall-3-outside 归图 registry & countermodels (test_guitu_registry.py)",
    "python3",
    ["-B", "-O", "-W", "error", "-m", "unittest", "discover", "-s", "tests", "-v"],
    repoRoot,
    { ...wen6InnerEnv, PYTHONPATH: repoRoot },
  );
  run(
    "24u. WFB2 文基自述.wen -> FiniteBasisRefinementEquiv static/WASM gate (--no-lean)",
    "python3",
    ["-B", "-O", wenRel("wen-becoming/verify_wfb1.py"), "--no-lean"],
    repoRoot,
    wen6InnerEnv,
  );
  run(
    "24v. WENLI1-5 文理 self-verification gate (6 proof modules + 37 tampers + 文理执核 + stage2==stage3)",
    "python3",
    ["-B", "-O", wenRel("wen-li/verify_wen_li_self.py")],
    repoRoot,
    wen6InnerEnv,
  );
}

if (activeStages.has("25")) {
  const wen6LeanEnv = { LEAN_NUM_THREADS: "1" };
  run(
    "25a. WEN6 M2a live Lean 4.30 zero-axiom equivalence gate",
    "python3",
    ["-B", "-O", wenRel("wen-becoming/verify_m2a.py")],
    repoRoot,
    wen6LeanEnv,
  );
  run(
    "25b. WEN6 M2b live Lean 4.30 zero-axiom equivalence gate",
    "python3",
    ["-B", "-O", wenRel("wen-becoming/verify_m2b.py")],
    repoRoot,
    wen6LeanEnv,
  );
  run(
    "25c. WEN6 M2c live Lean 4.30 zero-axiom equivalence gate",
    "python3",
    ["-B", "-O", wenRel("wen-becoming/verify_m2c.py")],
    repoRoot,
    wen6LeanEnv,
  );
  run(
    "25d. WEN6 M4 live Lean 4.30 Wall-4 self-proof zero-axiom replay",
    "python3",
    ["-B", "-O", wenRel("wen-meta/verify_m4.py")],
    repoRoot,
    wen6LeanEnv,
  );
  run(
    "25e. WEN6 WenEquivalence standalone live Lean 4.30 gate",
    "python3",
    ["-B", "-O", wenRel("wen-equivalence/check_wen_equivalence.py")],
    repoRoot,
    wen6LeanEnv,
  );
  run(
    "25f. WEN7 Four-Pillar Generative Core + 13 WenCoreEquiv live Lean 4.30 gate",
    "python3",
    ["-B", "-O", wenRel("wen-core/verify_wen_core.py")],
    repoRoot,
    wen6LeanEnv,
  );
  run(
    "25g. WEN8 P4 SeamLoop OpenGrowthSeamLoopEquiv live Lean 4.30 gate",
    "python3",
    ["-B", "-O", wenRel("wen-ideal/verify_open_growth.py")],
    repoRoot,
    wen6LeanEnv,
  );
  run(
    "25h. WEN8/WEN9 Six *IdealEquiv showcase essays live Lean 4.30 gate",
    "python3",
    ["-B", "-O", wenRel("wen-ideal/verify_ideal_essays.py")],
    repoRoot,
    wen6LeanEnv,
  );
  run(
    "25i. WFB2 文基自述.wen <-> DaoliGrammar.FiniteBasisRefinement live Lean 4.30 gate",
    "python3",
    ["-B", "-O", wenRel("wen-becoming/verify_wfb1.py")],
    repoRoot,
    wen6LeanEnv,
  );
}

if (hygienePassed) {
  if (skippedSiblingChecks.length > 0) {
    console.log("\n=== Skipped sibling-dependent checks (prc1-compiler absent) ===");
    for (const s of skippedSiblingChecks) {
      console.log(`- ${s}`);
    }
  }
  console.log(
    `\nPASSED ${plan.selected_stages.length} SELECTED DAOLI-WASM VERIFICATION STAGE(S) [mode=${plan.mode}, tier=${plan.tier}]${skippedSiblingChecks.length > 0 ? " (non-sibling checks)" : ""}.`,
  );
} else {
  console.error("\nStage 19 repository hygiene failed.");
  process.exitCode = 1;
}
