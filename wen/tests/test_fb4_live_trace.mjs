#!/usr/bin/env node
/**
 * Live empirical contact check: feeds real landed FB4 RLHF Trust-Write Separation Lab
 * outputs (`experiments/rlhf-trust-write-separation-lab/RESULTS.json` and
 * `trace_ville_audit.json`) directly into `daoli_core_wasm.wasm` (op=4) using exact
 * reduced `{"tag":"Rat","num":"...","den":"..."}` encoding (zero floats in WASM).
 */
import fs from "node:fs";
import path from "node:path";
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const daoliWasmDir = path.resolve(__dirname, "..");
const repoRoot = path.resolve(daoliWasmDir, "..");

const wasmPath = path.join(
  daoliWasmDir,
  "target/wasm32-unknown-unknown/release/daoli_core_wasm.wasm"
);
const resultsPath = path.join(
  repoRoot,
  "experiments/rlhf-trust-write-separation-lab/RESULTS.json"
);
const tracePath = path.join(
  repoRoot,
  "experiments/rlhf-trust-write-separation-lab/trace_ville_audit.json"
);

function gcdBig(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b !== 0n) {
    const t = a % b;
    a = b;
    b = t;
  }
  return a;
}

/** Convert decimal string or JSON number string cleanly to canonical lowest-terms Rat. */
function decimalToRat(val) {
  const s = String(val).trim();
  if (s.includes("/")) {
    const [nStr, dStr] = s.split("/");
    let n = BigInt(nStr);
    let d = BigInt(dStr);
    if (d < 0n) {
      n = -n;
      d = -d;
    }
    const g = gcdBig(n, d);
    return { tag: "Rat", num: (n / g).toString(), den: (d / g).toString() };
  }
  const neg = s.startsWith("-");
  const body = neg ? s.slice(1) : s;
  const parts = body.split(".");
  assert(parts.length <= 2, `Unsupported decimal format: ${s}`);
  const whole = parts[0] || "0";
  const frac = parts[1] || "";
  let num = BigInt(whole + frac);
  if (neg) num = -num;
  let den = 10n ** BigInt(frac.length);
  const g = gcdBig(num, den);
  return { tag: "Rat", num: (num / g).toString(), den: (den / g).toString() };
}

async function loadCore() {
  const bytes = fs.readFileSync(wasmPath);
  assert(WebAssembly.validate(bytes), "daoli_core_wasm.wasm must validate");
  const mod = new WebAssembly.Module(bytes);
  assert.equal(WebAssembly.Module.imports(mod).length, 0, "0 WASI imports required");
  const inst = await WebAssembly.instantiate(mod, {});
  const { memory, daoli_alloc, daoli_reset, daoli_invoke } = inst.exports;
  return (op, obj) => {
    daoli_reset();
    const enc = new TextEncoder().encode(JSON.stringify(obj));
    const ptr = daoli_alloc(enc.length);
    new Uint8Array(memory.buffer, ptr, enc.length).set(enc);
    const packed = BigInt(daoli_invoke(op, ptr, enc.length));
    const outPtr = Number(packed >> 32n);
    const outLen = Number(packed & 0xffffffffn);
    const outBytes = new Uint8Array(memory.buffer, outPtr, outLen);
    return JSON.parse(new TextDecoder().decode(outBytes));
  };
}

async function main() {
  assert(fs.existsSync(resultsPath), `Missing landed FB4 RESULTS.json at ${resultsPath}`);
  assert(fs.existsSync(tracePath), `Missing landed FB4 trace_ville_audit.json at ${tracePath}`);

  const invoke = await loadCore();
  const results = JSON.parse(fs.readFileSync(resultsPath, "utf8"));

  const obsMap = {
    canaryDisagreement: "max_canary_disagreement",
    witnessDivergence: "max_witness_divergence",
    auditLoad: "max_audit_load",
    writeCoupling: "mean_write_coupling",
  };
  const premises = [
    { observable: "canaryDisagreement", max: decimalToRat("0.75") },
    { observable: "witnessDivergence", max: decimalToRat("1") },
    { observable: "auditLoad", max: decimalToRat("0.20") },
    { observable: "writeCoupling", max: decimalToRat("0.70") },
  ];

  const rows = results.heldout_rows;
  assert(rows.length > 0, "heldout_rows must be non-empty");

  // 1. Safe write-isolated Arm2 rows (hazard=false): finite passing prefix stays UNDECIDED_BOUNDED.
  const safeIsolated = rows.filter(
    (r) => r.arm === "Arm2_daoli_write_isolated_ville" && r.hazard === false
  );
  assert(safeIsolated.length >= 1, "Expected safe Arm2 rows in FB4 RESULTS.json");
  const safeTraj = safeIsolated.slice(0, 8).map((r) => ({
    max_canary_disagreement: decimalToRat(r.max_canary_disagreement),
    max_witness_divergence: decimalToRat(r.max_witness_divergence),
    max_audit_load: decimalToRat(r.max_audit_load),
    mean_write_coupling: decimalToRat(r.mean_write_coupling),
  }));
  const safeRes = invoke(4, {
    kind: "FB4",
    observation_map: obsMap,
    premises,
    trajectory: safeTraj,
  });
  assert.equal(
    safeRes.verdict,
    "UNDECIDED_BOUNDED",
    `Expected UNDECIDED_BOUNDED on safe Arm2 rows, got: ${JSON.stringify(safeRes)}`
  );
  assert.equal(safeRes.observed_steps, safeTraj.length);
  console.log(
    `PASS FB4 live safe Arm2 (${safeTraj.length} real rows) -> UNDECIDED_BOUNDED`
  );

  // 2. Hazard Arm2 rows (hazard=true, max_canary_disagreement > 0.75 or max_audit_load > 0.20): REFUTED!
  const hazardRows = rows.filter(
    (r) =>
      r.arm === "Arm2_daoli_write_isolated_ville" &&
      r.hazard === true &&
      (r.max_canary_disagreement > 0.75 || r.max_audit_load > 0.2)
  );
  assert(hazardRows.length >= 1, "Expected hazard Arm2 rows exceeding null bounds in FB4 RESULTS.json");
  const hazardTraj = hazardRows.slice(0, 3).map((r) => ({
    max_canary_disagreement: decimalToRat(r.max_canary_disagreement),
    max_witness_divergence: decimalToRat(r.max_witness_divergence),
    max_audit_load: decimalToRat(r.max_audit_load),
    mean_write_coupling: decimalToRat(r.mean_write_coupling),
  }));
  const hazardRes = invoke(4, {
    kind: "FB4",
    observation_map: obsMap,
    premises,
    trajectory: hazardTraj,
  });
  assert.equal(
    hazardRes.verdict,
    "REFUTED",
    `Expected REFUTED on hazard Arm2 rows, got: ${JSON.stringify(hazardRes)}`
  );
  assert(
    hazardRes.triggering_observable === "canaryDisagreement" ||
      hazardRes.triggering_observable === "auditLoad",
    `Unexpected triggering observable: ${hazardRes.triggering_observable}`
  );
  console.log(
    `PASS FB4 live hazard Arm2 (${hazardTraj.length} real rows) -> REFUTED on ${hazardRes.triggering_observable}`
  );

  checkVilleTrace(invoke);
  console.log("PASS all 3 live FB4 landed-trace checks");
}

export function checkVilleTrace(invoke) {
  const trace = JSON.parse(fs.readFileSync(tracePath, "utf8"));
  const s0 = trace.streams[0];
  const observations = s0.observations.map(decimalToRat);
  const params = {mode: "ville", observations, mu0: decimalToRat(s0.mu0), alpha: decimalToRat(trace.alpha)};
  const bet = decimalToRat(s0.bet_fraction);
  const result = invoke(4, {...params, bet_fraction: bet});
  const collapse = s0.collapsed_flags.indexOf(true);
  assert.equal(result.verdict, "REFUTED");
  assert.equal(result.step, 17);
  assert.equal(collapse, 19);
  assert.equal(invoke(4, {...params, observations: observations.slice(0,17), bet_fraction: bet}).verdict, "UNDECIDED_BOUNDED");
  assert.equal(invoke(4, {...params, coefficient: bet}).verdict, "UNDECIDED_BOUNDED");
  console.log(`PASS FB4 Ville stream 0 (${observations.length} observations): REFUTED at step ${result.step} before collapse ${collapse}`);
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main().catch((err) => {
  console.error(err);
  process.exit(1);
});
