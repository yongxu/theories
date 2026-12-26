#!/usr/bin/env node
/**
 * test_wen9_budget_and_guitu.mjs
 *
 * WEN9 Wave 2 gate:
 *   1. Frozen `daoli_kernel_wasm.wasm` (178,251 B) SHA-256 integrity.
 *   2. Ideal-Wen Wave 2 polish: `e.field` dot projection, implicit universes on recursors,
 *      `推`/`化` equality chains, reverse equalities, and `congrArg`.
 *   3. `归图` Wall-3-outside declaration (`omission_report.guitu_stubs`, `daoli-goal`, FW2 gate).
 *   4. Breaking the 16 MiB single-bundle ceiling safely (`op 5`/`op 6` up to 128 MiB):
 *      - Default 16 MiB `op 1` rejects `> 16 MiB` bundle cleanly (`MEMORY_BUDGET`).
 *      - `budget: { max_alloc_bytes: 67108864 }` passes `daoli_elab_wasm` + `op 5` + `op 6`
 *        with byte-identical Lean 4 export on BOTH frozen `daoli_kernel_wasm` and `wen-kernel.wasm`.
 */
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import crypto from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const daoliWasmDir = path.resolve(__dirname, "..");
const repoRoot = path.resolve(daoliWasmDir, "..");

const FROZEN_KERNEL_SIZE = 178251;
const FROZEN_KERNEL_SHA256 =
  "18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9";
const SIXTEEN_MIB = 16 * 1024 * 1024;
const THIRTY_TWO_MIB = 32 * 1024 * 1024;
const SIXTY_FOUR_MIB = 64 * 1024 * 1024;

function sha256(buf) {
  return crypto.createHash("sha256").update(buf).digest("hex");
}

function findMainRepoRoot() {
  try {
    const common = execFileSync("git", ["rev-parse", "--git-common-dir"], {
      cwd: repoRoot,
      encoding: "utf8",
    }).trim();
    const resolved = path.isAbsolute(common)
      ? common
      : path.resolve(repoRoot, common);
    return path.dirname(resolved);
  } catch {
    return repoRoot;
  }
}

function locateArtifact(relCandidates) {
  const roots = [repoRoot];
  const mainRoot = findMainRepoRoot();
  if (mainRoot !== repoRoot) roots.push(mainRoot);
  for (const r of roots) {
    for (const rel of relCandidates) {
      const p = path.join(r, "wen", rel);
      if (existsSync(p)) return p;
    }
  }
  throw new Error(`Could not locate artifact among ${relCandidates.join(", ")}`);
}

const elabPath = locateArtifact([
  "web/dist/daoli_elab_wasm.wasm",
  "target/wasm32-unknown-unknown/release/daoli_elab_wasm.wasm",
]);
const frozenPath = locateArtifact([
  "web/dist/daoli_kernel_wasm.wasm",
  "target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm",
]);
const wenKernelPath = locateArtifact(["web/dist/wen-kernel.wasm"]);

const frozenBytes = readFileSync(frozenPath);
assert.equal(frozenBytes.length, FROZEN_KERNEL_SIZE, "Frozen kernel size drift");
assert.equal(sha256(frozenBytes), FROZEN_KERNEL_SHA256, "Frozen kernel SHA-256 drift");

const elabMod = new WebAssembly.Module(readFileSync(elabPath));
const dkMod = new WebAssembly.Module(frozenBytes);
const wkMod = new WebAssembly.Module(readFileSync(wenKernelPath));

for (const [label, m] of [
  ["daoli_elab_wasm", elabMod],
  ["daoli_kernel_wasm", dkMod],
  ["wen-kernel", wkMod],
]) {
  assert.equal(WebAssembly.Module.imports(m).length, 0, `${label} must have 0 imports`);
}

const td = new TextDecoder();
function invokeRaw(mod, op, buf) {
  const inst = new WebAssembly.Instance(mod).exports;
  inst.daoli_reset();
  const ptr = inst.daoli_alloc(buf.length) >>> 0;
  new Uint8Array(inst.memory.buffer, ptr, buf.length).set(buf);
  const res = BigInt.asUintN(64, inst.daoli_invoke(op, ptr, buf.length));
  return Buffer.from(
    new Uint8Array(
      inst.memory.buffer,
      Number(res >> 32n),
      Number(res & 0xffffffffn),
    ),
  );
}

function u32le(n) {
  const b = Buffer.alloc(4);
  b.writeUInt32LE(n >>> 0);
  return b;
}

function budgetHeader(maxAllocBytes) {
  const b = Buffer.alloc(20);
  b.writeUInt32LE(2000000 >>> 0, 0);
  b.writeUInt32LE(16384 >>> 0, 4);
  b.writeUInt32LE(20000000 >>> 0, 8);
  b.writeUInt32LE(1024 >>> 0, 12);
  b.writeUInt32LE(maxAllocBytes >>> 0, 16);
  return b;
}
const FULL_64M_BUDGET = {
  max_steps: 2000000,
  max_level_branches: 16384,
  max_traversals: 20000000,
  max_depth: 1024,
  max_alloc_bytes: SIXTY_FOUR_MIB,
};

function runElabJson(obj) {
  const raw = invokeRaw(elabMod, 1, Buffer.from(JSON.stringify(obj), "utf8"));
  return JSON.parse(td.decode(raw));
}

function verifyOp1(mod, cert, goal) {
  const frame = Buffer.concat([
    Buffer.alloc(16),
    u32le(cert.length),
    cert,
    u32le(goal.length),
    goal,
  ]);
  return JSON.parse(td.decode(invokeRaw(mod, 1, frame)));
}

function verifyOp5(mod, cert, goal, maxAlloc) {
  const frame = Buffer.concat([
    budgetHeader(maxAlloc),
    u32le(cert.length),
    cert,
    u32le(goal.length),
    goal,
  ]);
  return JSON.parse(td.decode(invokeRaw(mod, 5, frame)));
}

function exportOp6(mod, cert, maxAlloc) {
  const frame = Buffer.concat([budgetHeader(maxAlloc), u32le(cert.length), cert]);
  return JSON.parse(td.decode(invokeRaw(mod, 6, frame)));
}

// ---------------------------------------------------------------------------
// 1. Wave 2 syntax + automation: e.field, implicit univ, reverse-eq 推/化, congrArg
// ---------------------------------------------------------------------------
const suxu = readFileSync(path.join(repoRoot, "wen/history/wen3-archive/wen-core/素序.wen"), "utf8");
const sugarSrc = `引 素序;
构 State : Type 曰 reserve : 数、switched : 然否。
构 Outer : Type 曰 inner : State。
定 nextReserve (n : 数) : 数 曰 数之归 (函 (_ : 数) => 数) 零 (函 (k _ : 数) => 继 k) n。
境 (a b c : 数) (s1 s2 : State) (w : Outer) 曰 {
  律 pred_succ_ok : nextReserve (继 a) 同于 继 a 证 { 自反 };
  律 nested_dot_ok : w.inner.reserve 同于 State.reserve w.inner 证 { 自反 };
  律 rev_chain_fwd (h1 : a = b) (h2 : b = c) : c 同于 a 证 { 推 };
  律 rev_chain_simp (h1 : a = b) (h2 : b = c) : c 同于 a 证 { 化 };
  律 congr_succ_fwd (h : a = b) : 继 a 同于 继 b 证 { 推 };
  律 congr_proj_simp (h : s1 = s2) : s1.reserve 同于 s2.reserve 证 { 化 };
}
`;
const sugarRes = runElabJson({
  entry: "wen9_sugar",
  modules: { "素序": suxu, wen9_sugar: sugarSrc },
  export_lean4: false,
});
assert.equal(sugarRes.ok, true, `Wave 2 sugar failed: ${JSON.stringify(sugarRes)}`);
assert.equal(sugarRes.goal_origin, "daoli-goal");
assert.equal(sugarRes.root_eff.stratum, "S1");
const sugarCert = Buffer.from(sugarRes.dcert);
const sugarGoal = Buffer.from(sugarRes.goal_dcert);
const sugarDk = verifyOp1(dkMod, sugarCert, sugarGoal);
const sugarWk = verifyOp1(wkMod, sugarCert, sugarGoal);
assert.equal(sugarDk.ok, true);
assert.equal(sugarWk.ok, true);
assert.equal(sugarDk.root_id, sugarWk.root_id);
assert.equal(sugarDk.sha256, sugarWk.sha256);

// ---------------------------------------------------------------------------
// 2. Wall-3-outside `归图` declaration & FW2 S3 guard
// ---------------------------------------------------------------------------
const guituSrc = `序。
归图 KL_DPI : Type 0 曰 域桩("OperationalSpace quantitative KL-DPI monotonicity outside Wall 3")。
归图 FiniteWidth : Type 0 曰 域桩("StatisticalLearningBounds matrix concentration outside Wall 3")。
律 uses_guitu (x : FiniteWidth) (y : KL_DPI) : (x 同于 x) ∧ (y 同于 y) 证 { 立; 自反; 自反 };
`;
const guituRes = runElabJson({ source: guituSrc, export_lean4: false });
assert.equal(guituRes.ok, true, `归图 decl failed: ${JSON.stringify(guituRes)}`);
assert.equal(guituRes.goal_origin, "daoli-goal");
assert.ok(guituRes.omission_report, "missing omission_report");
assert.equal(guituRes.omission_report.guitu_stubs.length, 2, "expected 2 guitu_stubs");
const guituSymbols = guituRes.omission_report.guitu_stubs.map((g) => g.symbol).sort();
assert.deepEqual(guituSymbols, ["FiniteWidth", "KL_DPI"]);

const badEmptyGuitu = `序。\n归图 EmptyStub : Type 0 曰 域桩("")。\n`;
const badEmptyRes = runElabJson({ source: badEmptyGuitu, export_lean4: false });
assert.equal(badEmptyRes.ok, false, "Empty 域桩 must fail with E-GUITU-UNANCHORED");
assert.match(`${badEmptyRes.code} ${badEmptyRes.detail}`, /E-GUITU-UNANCHORED/);

const badHanSymRes = runElabJson({ source: `序。\n归图 错桩 : Type 0 曰 域桩("x")。\n`, export_lean4: false });
assert.equal(badHanSymRes.ok, false, "Non-ASCII 归图 symbol must fail with E-GUITU-MISSING");
assert.match(`${badHanSymRes.code} ${badHanSymRes.detail}`, /E-GUITU-MISSING/);

const badNormRes = runElabJson({
  source: `序。\n归图 NormStub : Type 0 曰 域桩("x")。\n律 bad (x : NormStub) : 愿 则 (x 同于 x) 证 { 入 _; 自反 };\n`,
  export_lean4: false,
});
assert.equal(badNormRes.ok, false, "FW2 normative taint inside 归图 theorem must be rejected");

// ---------------------------------------------------------------------------
// 3. > 16 MiB bundle breaks 16 MiB op 1 ceiling cleanly & passes op 5/op 6 dual-kernel
// ---------------------------------------------------------------------------
const baseProbe = readFileSync(
  path.join(repoRoot, "wen/history/wen3-archive/wen-ideal/open_growth_probe.wen"),
  "utf8",
);
// Replace terminal root line to attach extra deepNat equality proofs pushing alloc > 16 MiB.
const marker = "律 SeamLoop_spine_all (P:命) (h:P):P 证";
const idx = baseProbe.indexOf(marker);
assert.ok(idx > 0, "marker missing in open_growth_probe.wen");
const prefix = baseProbe.slice(0, idx);
function makeOver16Module(count) {
  const extra = [];
  for (let i = 0; i < count; i++) {
    extra.push(
      `律 extra_facade_${i}:` +
        `(@MonitorControlledPlant.res PlantState sharedFacadePlant (@rawDrainOrbit PlantState sharedFacadePlant rw_s0 (继 (继 (继 零))))=零∧` +
        `(@LoopState.switched PlantState 数 (@monitorControlledOrbit PlantState 数 sharedFacadePlant PlantState.sub (stepViolationMonitor (继 零)) rw_s0 (继 (继 零)))=然∧` +
        `FiberViabilitySplit FinitePlantHistory (List.{0} 数) (obsPrefix (继 (继 (继 零)))) historyViable)) 证 ` +
        `确 ⟨自同 零,⟨自同 然,⟨FinitePlantHistory.mk (函 (_:数)=>继 零) (继 零),⟨FinitePlantHistory.mk (函 (_:数)=>继 零) 零,⟨自同 (obsPrefix (继 (继 (继 零))) (FinitePlantHistory.mk (函 (_:数)=>继 零) (继 零))),⟨Le.refl (继 零),(函 hbad=>not_succ_le_zero 零 hbad)⟩⟩⟩⟩⟩⟩。`,
    );
  }
  const calls = Array.from({ length: count }, (_, i) => `      令 _:=@extra_facade_${i};`).join("\n");
  return (
    prefix +
    extra.join("\n") +
    "\n律 SeamLoop_over16_all (P:命) (h:P):P 证\n" +
    "  确 (令 _:=@agree_refutes_factorizing_cert;\n" +
    "      令 _:=@recognition_backedge_early_saves_vs_late_collapses;\n" +
    "      令 _:=@facade_collapse_witness;\n" +
    calls +
    "\n      h)。\n"
  );
}

let bigAllocModule = "";
for (const n of [4, 8, 12, 16, 20]) {
  const cand = makeOver16Module(n);
  const probe64 = runElabJson({
    entry: "over16",
    modules: { over16: cand },
    export_lean4: false,
    budget: FULL_64M_BUDGET,
  });
  assert.equal(probe64.ok, true, `64 MiB probe failed at n=${n}: ${JSON.stringify(probe64)}`);
  if ((probe64.alloc_bytes || 0) > THIRTY_TWO_MIB) {
    bigAllocModule = cand;
    break;
  }
}
assert.ok(bigAllocModule.length > 0, "Failed to construct > 32 MiB bundle");

// Verify default 16 MiB fails cleanly with MEMORY_BUDGET, and 64 MiB op 5/op 6 passes!
const fail16 = runElabJson({
  entry: "over16",
  modules: { over16: bigAllocModule },
  export_lean4: false,
});
assert.equal(fail16.ok, false, "Expected >16 MiB bundle to fail default 16 MiB budget");
assert.match(
  `${fail16.code} ${fail16.detail}`,
  /MEMORY_BUDGET|E-LIMIT/,
  `Expected budget limit failure, got: ${JSON.stringify(fail16)}`,
);

const pass64 = runElabJson({
  entry: "over16",
  modules: { over16: bigAllocModule },
  export_lean4: false,
  budget: FULL_64M_BUDGET,
});
assert.equal(pass64.ok, true, `64 MiB elab failed: ${JSON.stringify(pass64)}`);
assert.equal(pass64.goal_origin, "daoli-goal");
assert.ok(
  pass64.alloc_bytes > THIRTY_TWO_MIB,
  `Expected alloc_bytes > 32 MiB, got ${pass64.alloc_bytes}`,
);
assert.equal(pass64.max_alloc_bytes, SIXTY_FOUR_MIB);

const overCert = Buffer.from(pass64.dcert);
const overGoal = Buffer.from(pass64.goal_dcert);

// Frozen kernel op 1 (default 16/32 MiB limits) must reject it cleanly, while op 5 + op 6 pass on BOTH kernels!
const frozenOp1Reject = verifyOp1(dkMod, overCert, overGoal);
assert.equal(frozenOp1Reject.ok, false, "op 1 default limits should reject >32 MiB bundle");
assert.match(JSON.stringify(frozenOp1Reject), /MEMORY_BUDGET|Limit/);

const dkOp5 = verifyOp5(dkMod, overCert, overGoal, SIXTY_FOUR_MIB);
const wkOp5 = verifyOp5(wkMod, overCert, overGoal, SIXTY_FOUR_MIB);
assert.equal(dkOp5.ok, true, `frozen op 5 failed: ${JSON.stringify(dkOp5)}`);
assert.equal(wkOp5.ok, true, `wen-kernel op 5 failed: ${JSON.stringify(wkOp5)}`);
assert.equal(dkOp5.root_id, wkOp5.root_id);
assert.equal(dkOp5.sha256, wkOp5.sha256);
assert.equal(dkOp5.steps, wkOp5.steps);
assert.ok(dkOp5.alloc_bytes > THIRTY_TWO_MIB, "kernel op 5 alloc_bytes must exceed 32 MiB");

const dkOp6 = exportOp6(dkMod, overCert, SIXTY_FOUR_MIB);
const wkOp6 = exportOp6(wkMod, overCert, SIXTY_FOUR_MIB);
assert.equal(dkOp6.ok, true, `frozen op 6 failed: ${JSON.stringify(dkOp6)}`);
assert.equal(wkOp6.ok, true, `wen-kernel op 6 failed: ${JSON.stringify(wkOp6)}`);
assert.equal(dkOp6.lean4, wkOp6.lean4, "op 6 dual-kernel Lean 4 export must be byte-identical");
assert.match(dkOp6.lean4, /theorem SeamLoop_over16_all/);

console.log(
  JSON.stringify({
    ok: true,
    frozen_kernel_sha256: FROZEN_KERNEL_SHA256,
    sugar_stratum: sugarRes.root_eff.stratum,
    guitu_stubs: guituSymbols,
    over16_alloc_bytes: dkOp5.alloc_bytes,
    over16_max_alloc_bytes: SIXTY_FOUR_MIB,
    over16_op6_lean4_bytes: Buffer.byteLength(dkOp6.lean4, "utf8"),
  }),
);
