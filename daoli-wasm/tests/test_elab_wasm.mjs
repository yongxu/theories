import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import path from 'node:path';

assert.equal(process.versions.node.split('.')[0], '23', 'Use pinned Node 23');

const args = process.argv.slice(2);
let dumpDir = null;
if (args.length === 2 && args[0] === '--dump-lean-dir') {
  dumpDir = args[1];
  mkdirSync(dumpDir, { recursive: true });
} else if (args.length !== 0) {
  throw new Error('usage: node test_elab_wasm.mjs [--dump-lean-dir DIR]');
}

const elabBytes = readFileSync(
  new URL('../target/wasm32-unknown-unknown/release/daoli_elab_wasm.wasm', import.meta.url),
);
const kernelBytes = readFileSync(
  new URL('../target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm', import.meta.url),
);

// --- 1. WASM validation, 0 imports, exports, and 0-float binary inspection ---
function parseSections(bytes) {
  assert.deepEqual([...bytes.subarray(0, 8)], [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]);
  let p = 8;
  const out = [];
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
  while (p < bytes.length) {
    const id = bytes[p++];
    const len = uleb();
    out.push({ id, start: p, end: p + len });
    p += len;
  }
  assert.equal(p, bytes.length);
  return out;
}

function assertZeroFloats(bytes) {
  const secs = parseSections(bytes);
  const uleb = (state) => {
    let n = 0;
    let shift = 0;
    while (true) {
      const b = bytes[state.p++];
      n += (b & 0x7f) * 2 ** shift;
      if ((b & 0x80) === 0) return n;
      shift += 7;
    }
  };
  const sleb = (state) => {
    let b;
    do {
      b = bytes[state.p++];
    } while ((b & 0x80) !== 0);
  };
  const readValType = (state) => {
    const t = bytes[state.p++];
    assert.notEqual(t, 0x7d, 'f32 type forbidden in WASM');
    assert.notEqual(t, 0x7c, 'f64 type forbidden in WASM');
    return t;
  };

  // Type section (id = 1)
  const typeSec = secs.find((s) => s.id === 1);
  if (typeSec) {
    const st = { p: typeSec.start };
    const count = uleb(st);
    for (let i = 0; i < count; i++) {
      assert.equal(bytes[st.p++], 0x60);
      const np = uleb(st);
      for (let j = 0; j < np; j++) readValType(st);
      const nr = uleb(st);
      for (let j = 0; j < nr; j++) readValType(st);
    }
    assert.equal(st.p, typeSec.end);
  }

  // Code section (id = 10): check locals and scan opcodes
  const codeSec = secs.find((s) => s.id === 10);
  assert.ok(codeSec, 'missing code section');
  const st = { p: codeSec.start };
  const fnCount = uleb(st);
  const floatOpcodes = new Set([
    0x2a, 0x2b, 0x38, 0x39, 0x43, 0x44,
    0x5b, 0x5c, 0x5d, 0x5e, 0x5f, 0x60, 0x61, 0x62, 0x63, 0x64, 0x65, 0x66,
  ]);
  for (let op = 0x8b; op <= 0xa6; op++) floatOpcodes.add(op);
  for (let op = 0xb2; op <= 0xbf; op++) floatOpcodes.add(op);

  for (let f = 0; f < fnCount; f++) {
    const bodySize = uleb(st);
    const end = st.p + bodySize;
    const localGroups = uleb(st);
    for (let g = 0; g < localGroups; g++) {
      uleb(st);
      readValType(st);
    }
    while (st.p < end) {
      const op = bytes[st.p++];
      assert.ok(!floatOpcodes.has(op), `float opcode 0x${op.toString(16)} forbidden in WASM`);
      if (op === 0x02 || op === 0x03 || op === 0x04) {
        // blocktype: 0x40, valtype, or sleb33
        const bt = bytes[st.p];
        assert.notEqual(bt, 0x7d, 'f32 blocktype forbidden');
        assert.notEqual(bt, 0x7c, 'f64 blocktype forbidden');
        if (bt === 0x40 || bt === 0x7f || bt === 0x7e || bt === 0x7b || bt === 0x70 || bt === 0x6f) {
          st.p++;
        } else {
          sleb(st);
        }
      } else if (op === 0x0c || op === 0x0d || op === 0x10 || op === 0x12 || op === 0x20 || op === 0x21 || op === 0x22 || op === 0x23 || op === 0x24 || op === 0x3f || op === 0x40) {
        uleb(st);
      } else if (op === 0x0e) {
        const n = uleb(st);
        for (let i = 0; i <= n; i++) uleb(st);
      } else if (op === 0x11 || op === 0x13) {
        uleb(st);
        uleb(st);
      } else if (op === 0x1c) {
        const n = uleb(st);
        for (let i = 0; i < n; i++) readValType(st);
      } else if (op >= 0x28 && op <= 0x3e) {
        uleb(st);
        uleb(st);
      } else if (op === 0x41 || op === 0x42) {
        sleb(st);
      } else if (op === 0xfc) {
        const sub = uleb(st);
        assert.ok(sub > 7, `float-to-int trunc opcode 0xfc ${sub} forbidden`);
        if (sub === 8 || sub === 10 || sub === 12) {
          uleb(st);
          uleb(st);
        } else if (sub === 9 || sub === 11 || sub >= 13) {
          uleb(st);
        }
      }
    }
    assert.equal(st.p, end);
  }
  assert.equal(st.p, codeSec.end);
}

assert.equal(WebAssembly.validate(elabBytes), true);
const elabMod = new WebAssembly.Module(elabBytes);
assert.deepEqual(WebAssembly.Module.imports(elabMod), []);
const elabExports = WebAssembly.Module.exports(elabMod)
  .map(({ name, kind }) => [name, kind])
  .sort();
assert.deepEqual(elabExports, [
  ['daoli_alloc', 'function'],
  ['daoli_invoke', 'function'],
  ['daoli_reset', 'function'],
  ['memory', 'memory'],
]);
assertZeroFloats(elabBytes);
console.log(
  `PASS daoli_elab_wasm.wasm: ${elabBytes.length} bytes, valid, 0 imports, 0 floats, exports: ${elabExports.map(([n]) => n).join(', ')}`,
);

assert.equal(WebAssembly.validate(kernelBytes), true);
assert.equal(kernelBytes.length, 178251, 'daoli_kernel_wasm.wasm frozen byte length');
assert.equal(
  createHash('sha256').update(kernelBytes).digest('hex'),
  '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9',
  'daoli_kernel_wasm.wasm frozen SHA-256',
);
const kernelMod = new WebAssembly.Module(kernelBytes);
assert.deepEqual(WebAssembly.Module.imports(kernelMod), []);

const elabInst = new WebAssembly.Instance(elabMod).exports;
const kernelInst = new WebAssembly.Instance(kernelMod).exports;
const decoder = new TextDecoder('utf-8', { fatal: true });
const encoder = new TextEncoder();

function invokeRaw(inst, op, inputBuf = Buffer.alloc(0)) {
  inst.daoli_reset();
  const ptr = inst.daoli_alloc(inputBuf.length) >>> 0;
  new Uint8Array(inst.memory.buffer, ptr, inputBuf.length).set(inputBuf);
  const res = BigInt.asUintN(64, inst.daoli_invoke(op, ptr, inputBuf.length));
  const outPtr = Number(res >> 32n);
  const outLen = Number(res & 0xffffffffn);
  return Buffer.from(new Uint8Array(inst.memory.buffer, outPtr, outLen));
}

function invokeJson(inst, op, objOrBuf) {
  const buf = Buffer.isBuffer(objOrBuf)
    ? objOrBuf
    : Buffer.from(typeof objOrBuf === 'string' ? objOrBuf : JSON.stringify(objOrBuf), 'utf8');
  return JSON.parse(decoder.decode(invokeRaw(inst, op, buf)));
}

function u32le(n) {
  const b = Buffer.alloc(4);
  b.writeUInt32LE(n >>> 0);
  return b;
}

function verifyInKernelWasm(certBuf, goalBuf) {
  const frame = Buffer.concat([
    Buffer.alloc(16),
    u32le(certBuf.length),
    certBuf,
    u32le(goalBuf.length),
    goalBuf,
  ]);
  return invokeJson(kernelInst, 1, frame);
}

function exportLeanInKernelWasm(certBuf) {
  return invokeJson(kernelInst, 2, certBuf);
}

let passedTests = 0;

// --- 2. ABI & Reset invariants ---
assert.equal(elabInst.daoli_invoke(4, elabInst.memory.buffer.byteLength - 1, 2), 0n);
const p0 = elabInst.daoli_alloc(32);
assert.notEqual(elabInst.daoli_alloc(32), p0);
elabInst.daoli_reset();
assert.equal(elabInst.daoli_alloc(32), p0);
assert.deepEqual(invokeJson(elabInst, 4, Buffer.alloc(0)), {
  ok: true,
  module: 'daoli-elab',
  version: 1,
  zero_wasi: true,
  zero_floats: true,
  tcb_expansion: 0,
});
passedTests += 2;
console.log('PASS ABI arena reset & op=4 info');

// --- 3. Inside-Wall Proofs: EN / ZH / 文 replayed in BOTH daoli-kernel WASM and Lean 4 dump ---
const insideCases = [
  {
    id: 'poly_id_en',
    root: 'poly_id_true',
    expectedStratum: 'S1',
    expectedOffers: [],
    source: `
prelude;
def poly_id {A : Type} (x : A) : A := x;
theorem poly_id_true : DEq DBool (poly_id btrue) btrue := by {
  rfl;
};
`,
  },
  {
    id: 'poly_id_wen',
    root: '恒等真',
    expectedStratum: 'S1',
    expectedOffers: [],
    source: `
序;
术 恒等 {甲 : Type} (乙 : 甲) : 甲 := 乙;
律 恒等真 [理] : 恒等 btrue 同于 btrue := 证 { 自反 };
`,
  },
  {
    id: 'modus_ponens_en',
    root: 'modus_ponens',
    expectedStratum: 'S1',
    expectedOffers: [],
    source: `
prelude;
theorem modus_ponens : forall (P Q : Prop), (P -> Q) -> P -> Q := by {
  intro P Q hpq hp;
  apply hpq;
  exact hp;
};
`,
  },
  {
    id: 'modus_ponens_zh',
    root: '假言推理',
    expectedStratum: 'S1',
    expectedOffers: [],
    source: `
序;
定理 假言推理 [S1] : 凡 (甲 乙 : 命), (甲 即 乙) 即 甲 即 乙 := 以证 {
  引入 甲 乙 推 甲证;
  用 推;
  确证 甲证;
};
`,
  },
  {
    id: 'bool_bnot_bnot_en',
    root: 'bnot_bnot',
    expectedStratum: 'S1',
    expectedOffers: [],
    source: `
prelude;
theorem bnot_bnot : forall (b : DBool), bnot (bnot b) = b := by {
  intro b;
  cases b;
  rfl;
  rfl;
};
`,
  },
  {
    id: 'bool_decide_neq_en',
    root: 'bool_true_ne_false',
    expectedStratum: 'S1',
    expectedOffers: [],
    source: `
prelude;
theorem bool_true_ne_false : ~(btrue = bfalse) := by {
  decide;
};
`,
  },
  {
    id: 'nat_add_2_3_wen',
    root: '二加三同五',
    expectedStratum: 'S1',
    expectedOffers: [],
    source: `
序;
律 二加三同五 [理] : dadd 2 3 同于 5 := 证 { 决 };
`,
  },
  {
    id: 'nat_add_zero_right_ind_en',
    root: 'add_zero_right',
    expectedStratum: 'S1',
    expectedOffers: [],
    source: `
prelude;
theorem add_zero_right : forall (n : DNat), dadd n 0 = n := by {
  intro n;
  induction n;
  rfl;
  rw ih;
  rfl;
};
`,
  },
  {
    id: 'nat_add_succ_right_en',
    root: 'add_succ_right',
    expectedStratum: 'S1',
    expectedOffers: [],
    source: `
prelude;
theorem add_succ_right : forall (n m : DNat), dadd n (DNat.succ m) = DNat.succ (dadd n m) := by {
  intro n m;
  induction n;
  rfl;
  rw ih;
  rfl;
};
`,
  },
  {
    id: 'fw2_clean_s1_en',
    root: 'fw2_clean_s1',
    expectedStratum: 'S1',
    expectedOffers: [],
    source: `
prelude;
theorem fw2_clean_s1 [S1] : forall (P : Prop), P -> P := by {
  intro P h;
  exact h;
};
`,
  },
  {
    id: 'fw2_tainted_s2_en',
    root: 'fw2_tainted_s2',
    expectedStratum: 'S2',
    expectedOffers: [1],
    source: `
prelude;
offer shengsheng (id := 1) : "keep future open";
def tainted_bool [S2@1] : DBool := btrue;
theorem fw2_tainted_s2 [S2@1] : DEq DBool btrue btrue := by {
  exact (let _ := tainted_bool in DEq.refl btrue);
};
`,
  },
];

for (const c of insideCases) {
  const res = invokeJson(elabInst, 1, { source: c.source, export_lean4: true });
  assert.equal(res.ok, true, `${c.id}: ${JSON.stringify(res)}`);
  assert.equal(res.verdict, 'PROVED_VERIFIED', c.id);
  assert.equal(res.root_eff.stratum, c.expectedStratum, c.id);
  assert.deepEqual(res.root_eff.offers, c.expectedOffers, c.id);

  const certBuf = Buffer.from(res.dcert);
  const goalBuf = Buffer.from(res.goal_dcert);
  const hash = createHash('sha256').update(certBuf.subarray(0, -32)).digest('hex');
  assert.equal(res.sha256, hash, c.id);

  // Replay independently in daoli_kernel_wasm.wasm!
  const kver = verifyInKernelWasm(certBuf, goalBuf);
  assert.equal(kver.ok, true, `kernel verify ${c.id}: ${JSON.stringify(kver)}`);
  assert.equal(kver.root_id, res.root_id, c.id);
  assert.equal(kver.sha256, hash, c.id);

  const kexp = exportLeanInKernelWasm(certBuf);
  if (c.expectedStratum === 'S1') {
    assert.equal(kexp.ok, true, `kernel export ${c.id}: ${JSON.stringify(kexp)}`);
    assert.match(kexp.lean4, /^#print axioms /m, c.id);
    if (dumpDir) {
      writeFileSync(path.join(dumpDir, `${c.id}.lean`), kexp.lean4, 'utf8');
    }
  } else {
    assert.equal(kexp.ok, false, `non-S1 kernel export ${c.id} must be rejected`);
    assert.equal(kexp.code, 'E-FW2-TAINT-DROP', c.id);
    assert.equal(res.lean4 ?? null, null, `${c.id} elab must omit lean4 on non-S1`);
  }
  passedTests++;
  console.log(`PASS inside-wall [${c.id}]: kernel verified (root=${kver.root_id}, stratum=${c.expectedStratum})`);
}

// --- 4. Standalone LCF tactic against caller-supplied goal_dcert (op=5 & op=1) ---
{
  const mpRes = invokeJson(elabInst, 1, {
    source: `
prelude;
theorem mp_goal : forall (P Q : Prop), (P -> Q) -> P -> Q := by {
  intro P Q hpq hp;
  apply hpq;
  exact hp;
};
`,
  });
  const goalBytes = Buffer.from(mpRes.goal_dcert);
  const frame = Buffer.concat([
    u32le(goalBytes.length),
    goalBytes,
    Buffer.from('by { intro P Q hpq hp; apply hpq; exact hp; }', 'utf8'),
  ]);
  const res5 = invokeJson(elabInst, 5, frame);
  assert.equal(res5.ok, true, JSON.stringify(res5));
  const kver5 = verifyInKernelWasm(Buffer.from(res5.dcert), goalBytes);
  assert.equal(kver5.ok, true, JSON.stringify(kver5));

  // Tamper and wrong-goal checks against kernel WASM
  const tampered = Buffer.from(res5.dcert);
  tampered[12] ^= 1;
  assert.equal(verifyInKernelWasm(tampered, goalBytes).code, 'E-CERT-BAD-CHECKSUM');

  const idRes = invokeJson(elabInst, 1, {
    source: `prelude; theorem id_goal : forall (P : Prop), P -> P := by { intro P h; exact h; };`,
  });
  assert.equal(
    verifyInKernelWasm(Buffer.from(res5.dcert), Buffer.from(idRes.goal_dcert)).code,
    'E-CERT-ROOT-MISMATCH',
  );
  passedTests += 3;
  console.log('PASS standalone LCF op=5 + kernel tamper & wrong-goal rejection');
}

// --- 5. Outside-Wall Honest Stops ---
const outsideCases = [
  {
    id: 'higher_order_non_miller_app',
    verdict: 'WALL_UNDECIDABLE_DELEGATE',
    code: 'E-ELAB-HIGHER-ORDER-UNIFICATION',
    source: `
prelude;
theorem ho_fail : forall (x : DNat), DNat := by {
  intro x;
  unify ((_ : DNat -> DNat) (DNat.succ DNat.zero)) with (DNat.succ DNat.zero);
  exact x;
};
`,
  },
  {
    id: 'higher_order_non_miller_dup_var',
    verdict: 'WALL_UNDECIDABLE_DELEGATE',
    code: 'E-ELAB-HIGHER-ORDER-UNIFICATION',
    source: `
prelude;
theorem ho_dup : forall (x : DNat), DNat := by {
  intro x;
  unify ((_ : DNat -> DNat -> DNat) x x) with x;
  exact x;
};
`,
  },
  {
    id: 'fw2_s3_to_s1_smuggle',
    verdict: 'REJECTED',
    code: 'E-FW2-TAINT-DROP',
    source: `
prelude;
def s3_val [S3@7] : DBool := btrue;
theorem smuggle [S1] : DEq DBool btrue btrue := by {
  exact (let _ := s3_val in DEq.refl btrue);
};
`,
  },
  {
    id: 'fw2_u_reading_leak',
    verdict: 'REJECTED',
    code: 'E-READ-IMPORT',
    source: `
prelude;
reading obs (id := 9) : "empirical trace";
def u_leak [S1] : DBool := obs;
`,
  },
  {
    id: 'fw2_offer_lean_anchor',
    verdict: 'REJECTED',
    code: 'E-FW2-OFFER-LEAN-ANCHOR',
    source: `
prelude;
offer bad_offer (id := 3) [lean_anchor] : "smuggled";
theorem dummy : DTrue := DTrue.intro;
`,
  },
  {
    id: 'partial_exiled',
    verdict: 'REJECTED',
    code: 'E-KERNEL-PARTIAL-LOGICAL',
    source: `
prelude;
partial def loop (x : DNat) : DNat := x;
`,
  },
  {
    id: 'bad_tactic_unsolved_goal',
    verdict: 'REJECTED',
    code: 'E-ELAB-UNSOLVED-GOALS',
    source: `
prelude;
theorem bad_tac : forall (P Q : Prop), P -> Q := by {
  intro P Q hp;
};
`,
  },
  {
    id: 'bad_tactic_subsingleton_elim',
    verdict: 'REJECTED',
    code: 'E-KERNEL-SUBSINGLETON-ELIM',
    source: `
prelude;
theorem bad_elim : forall (P Q : Prop), DOr P Q -> DBool := by {
  intro P Q h;
  cases h;
  exact btrue;
  exact bfalse;
};
`,
  },
];

for (const c of outsideCases) {
  const res = invokeJson(elabInst, 1, { source: c.source });
  assert.equal(res.ok, false, `${c.id} must fail`);
  assert.equal(res.verdict, c.verdict, `${c.id}: ${JSON.stringify(res)}`);
  assert.equal(res.code, c.code, `${c.id}: ${JSON.stringify(res)}`);
  passedTests++;
  console.log(`PASS outside-wall [${c.id}]: verdict=${res.verdict} code=${res.code}`);
}

// --- 6. Built-in op=3 wall suite check ---
{
  const suite = invokeJson(elabInst, 3, { export_lean4: false });
  assert.equal(suite.ok, true, JSON.stringify(suite));
  assert.equal(suite.passed, suite.total);
  passedTests++;
  console.log(`PASS op=3 wall suite (${suite.passed}/${suite.total})`);
}

// --- 7. CGG Op 8 elaboration hooks (op=6) + kernel replay + Lean 4 export ---
{
  const expectedHooks = [
    { id: 'reify_unfold_universe_lift', stratum: 'S1', offers: [] },
    { id: 'quot_pack_blindness_witness', stratum: 'S1', offers: [] },
    { id: 'live_ctx_revocable_expand_retract', stratum: 'S1', offers: [] },
    { id: 'pragmatics_zhige_and_offer_s5_isolation', stratum: 'S2', offers: [5] },
  ];
  const allHooks = invokeJson(elabInst, 6, { export_lean4: true });
  assert.equal(allHooks.ok, true, JSON.stringify(allHooks));
  assert.equal(allHooks.total, 4);
  assert.equal(allHooks.passed, 4);
  assert.equal(allHooks.cgg_op8_contract, 'daoli_elab_hooks');
  passedTests++;

  for (const h of expectedHooks) {
    const res = invokeJson(elabInst, 6, { hook: h.id, export_lean4: true });
    assert.equal(res.ok, true, `${h.id}: ${JSON.stringify(res)}`);
    assert.equal(res.hook, h.id);
    assert.equal(res.verdict, 'PROVED_VERIFIED', h.id);
    assert.equal(res.root_eff.stratum, h.stratum, h.id);
    assert.deepEqual(res.root_eff.offers, h.offers, h.id);
    assert.equal(res.firewall1_preserved, true, h.id);
    assert.equal(res.firewall2_preserved, true, h.id);
    assert.equal(res.offer_s5_isolated, true, h.id);

    const certBuf = Buffer.from(res.dcert);
    const goalBuf = Buffer.from(res.goal_dcert);
    const hash = createHash('sha256').update(certBuf.subarray(0, -32)).digest('hex');
    assert.equal(res.sha256, hash, h.id);

    const kver = verifyInKernelWasm(certBuf, goalBuf);
    assert.equal(kver.ok, true, `kernel verify hook ${h.id}: ${JSON.stringify(kver)}`);
    assert.equal(kver.root_id, res.root_id, h.id);
    assert.equal(kver.sha256, hash, h.id);

    const kexp = exportLeanInKernelWasm(certBuf);
    if (h.stratum === 'S1') {
      assert.equal(kexp.ok, true, `kernel export hook ${h.id}: ${JSON.stringify(kexp)}`);
      assert.match(kexp.lean4, /^#print axioms /m, h.id);
      if (dumpDir) {
        writeFileSync(path.join(dumpDir, `${h.id}.lean`), kexp.lean4, 'utf8');
      }
    } else {
      assert.equal(kexp.ok, false, `non-S1 hook ${h.id} kernel export must be rejected`);
      assert.equal(kexp.code, 'E-FW2-TAINT-DROP', h.id);
      assert.equal(res.lean4 ?? null, null, `${h.id} elab must omit lean4 on non-S1`);
    }
    passedTests++;
    console.log(`PASS op=6 CGG hook [${h.id}]: kernel verified (root=${kver.root_id}, stratum=${h.stratum})`);
  }

  const badHook = invokeJson(elabInst, 6, { hook: 'unknown_hook' });
  assert.equal(badHook.ok, false);
  assert.equal(badHook.code, 'E-CGG-HOOK-UNKNOWN');
  passedTests++;
}

// --- 8. M5.2 Independent Goal Decoder G-ATK-1..4 + regression parity ---
{
  for (const id of ['poly_id_en', 'poly_id_wen', 'fw2_tainted_s2_en']) {
    assert.ok(insideCases.some((c) => c.id === id), `missing parity case ${id}`);
  }
  const atkCases = [
    {
      id: 'G-ATK-1',
      honest: `prelude;\ntheorem id_goal : forall (P : Prop), P -> P := by { intro P h; exact h; };`,
      atk: `prelude;\ntheorem id_goal : forall (P : Prop), P -> P -> P := by { intro P h1 h2; exact h1; };`,
    },
    {
      id: 'G-ATK-2',
      honest: `prelude;\noffer shengsheng (id := 1) : "o1";\noffer shengsheng (id := 2) : "o2";\ndef h2 [S2@2] : DBool := btrue;\ntheorem main [S2@2] : DEq DBool btrue btrue := by { exact (let _ := h2 in DEq.refl btrue); };`,
      atk: `prelude;\noffer shengsheng (id := 1) : "o1";\noffer shengsheng (id := 2) : "o2";\ndef h2 [S2@1] : DBool := btrue;\ntheorem main [S2@1] : DEq DBool btrue btrue := by { exact (let _ := h2 in DEq.refl btrue); };`,
    },
    {
      id: 'G-ATK-3',
      honest: `prelude;\ninductive Pair (A B : Type) : Type where | mk (fst : A) (snd : B) : Pair A B;\ntheorem pair_ok : forall (P : Prop), P -> P := by { intro P h; exact h; };`,
      atk: `prelude;\ninductive Pair (A B : Type) : Type where | mk (snd : B) (fst : A) : Pair A B;\ntheorem pair_ok : forall (P : Prop), P -> P := by { intro P h; exact h; };`,
    },
    {
      id: 'G-ATK-4',
      honest: `prelude;\ndef box_t : Type 1 := Type 0;\ntheorem univ_ok : forall (P : Prop), P -> P := by { intro P h; exact h; };`,
      atk: `prelude;\ndef box_t : Type 2 := Type 1;\ntheorem univ_ok : forall (P : Prop), P -> P := by { intro P h; exact h; };`,
    },
  ];
  for (const tc of atkCases) {
    const honestRes = invokeJson(elabInst, 1, { source: tc.honest });
    assert.equal(honestRes.ok, true, `${tc.id} honest: ${JSON.stringify(honestRes)}`);
    const atkRes = invokeJson(elabInst, 1, { source: tc.atk });
    assert.equal(atkRes.ok, true, `${tc.id} atk: ${JSON.stringify(atkRes)}`);
    const kMismatch = verifyInKernelWasm(Buffer.from(atkRes.dcert), Buffer.from(honestRes.goal_dcert));
    assert.equal(kMismatch.ok, false, tc.id);
    assert.equal(kMismatch.code, 'E-CERT-ROOT-MISMATCH', `${tc.id}: ${JSON.stringify(kMismatch)}`);
    if (tc.id === 'G-ATK-1') {
      const eMismatch = invokeJson(elabInst, 1, { source: tc.atk, goal_dcert: honestRes.goal_dcert });
      assert.equal(eMismatch.ok, false, tc.id);
      assert.equal(eMismatch.code, 'E-CERT-ROOT-MISMATCH', `${tc.id} op1: ${JSON.stringify(eMismatch)}`);
    }
    passedTests++;
    console.log(`PASS ${tc.id}: rejected with E-CERT-ROOT-MISMATCH`);
  }

  for (const [id, src] of [
    [
      'thm_with_param_s2',
      `prelude;\noffer shengsheng (id := 1) : "open";\ndef tainted_bool [S2@1] : DBool := btrue;\ntheorem thm_with_param [S2@1] (x : DBool) : DEq DBool x x := by { exact (let _ := tainted_bool in DEq.refl x); };`,
    ],
    [
      'def_with_param_s2',
      `prelude;\noffer shengsheng (id := 1) : "open";\ndef tainted_bool [S2@1] : DBool := btrue;\ndef def_with_param [S2@1] (x : DBool) : DBool := let _ := tainted_bool in x;`,
    ],
  ]) {
    const res = invokeJson(elabInst, 1, { source: src });
    assert.equal(res.ok, true, `${id}: ${JSON.stringify(res)}`);
    const kver = verifyInKernelWasm(Buffer.from(res.dcert), Buffer.from(res.goal_dcert));
    assert.equal(kver.ok, true, `${id} kernel: ${JSON.stringify(kver)}`);
    passedTests++;
    console.log(`PASS challenger parity [${id}]: kernel verified (root=${kver.root_id})`);
  }

  for (const [id, badSrc] of [
    [
      'opus_p1_unclosed_thm_paren',
      'prelude; theorem Y : DTrue := by { exact (DTrue.intro; }; theorem T : DFalse := by { exact magic; };',
    ],
    [
      'opus_p1_unbalanced_offer_paren',
      'prelude; offer p ( ( ); theorem T : DTrue := by { exact DTrue.intro; };',
    ],
  ]) {
    const res = invokeJson(elabInst, 1, { source: badSrc });
    assert.equal(res.ok, false, `${id}: ${JSON.stringify(res)}`);
    assert.equal(res.code, 'E-ELAB-SYNTAX', `${id}: ${JSON.stringify(res)}`);
    passedTests++;
    console.log(`PASS ${id}: rejected with ${res.code}`);
  }
}

// --- 9. M5.3: 引 module graphs, 构/类/例, 化/得/链, 算 (all replayed in daoli-kernel WASM) ---
{
  const replay = (id, res) => {
    assert.equal(res.ok, true, `${id}: ${JSON.stringify(res)}`);
    assert.equal(res.verdict, 'PROVED_VERIFIED', id);
    const certBuf = Buffer.from(res.dcert);
    const goalBuf = Buffer.from(res.goal_dcert);
    const hash = createHash('sha256').update(certBuf.subarray(0, -32)).digest('hex');
    assert.equal(res.sha256, hash, id);
    const kver = verifyInKernelWasm(certBuf, goalBuf);
    assert.equal(kver.ok, true, `kernel verify ${id}: ${JSON.stringify(kver)}`);
    assert.equal(kver.root_id, res.root_id, id);
    const kexp = exportLeanInKernelWasm(certBuf);
    assert.equal(kexp.ok, true, `kernel export ${id}: ${JSON.stringify(kexp)}`);
    assert.match(kexp.lean4, /^#print axioms /m, id);
    if (dumpDir) {
      writeFileSync(path.join(dumpDir, `${id}.lean`), kexp.lean4, 'utf8');
    }
    passedTests++;
    console.log(`PASS M5.3 [${id}]: kernel verified (root=${kver.root_id})`);
  };

  // 9a. Topological 引 compilation (diamond) + emitted cache round trip.
  const diamond = {
    A: 'prelude; def a : DNat := 1;',
    B: '引 A; def b : DNat := DNat.succ a;',
    C: 'import A; def c : DNat := dadd a a;',
    D: '引 B; 引 C; theorem b_eq_c : DEq DNat b c := by { rfl };',
  };
  const g = invokeJson(elabInst, 1, { entry: 'D', modules: diamond, export_lean4: true });
  replay('m53_import_diamond', g);
  assert.equal(g.order[g.order.length - 1], 'D');
  assert.equal(g.goal_origin, 'elaborated-statement');
  const rawDcert = invokeRaw(elabInst, 2, Buffer.from(JSON.stringify({ entry: 'D', modules: diamond })));
  assert.deepEqual([...rawDcert.subarray(0, 6)], [...Buffer.from('DCERT\x01', 'latin1')]);

  const modA = g.modules.find((m) => m.name === 'A');
  const goodCache = { A: { digest: modA.digest, sha256: modA.sha256, dcert: modA.dcert } };
  const hit = invokeJson(elabInst, 1, { entry: 'D', modules: diamond, cache: goodCache });
  assert.equal(hit.ok, true, JSON.stringify(hit));
  assert.equal(hit.modules.find((m) => m.name === 'A').cache_hit, true);
  const tampered = modA.dcert.slice();
  tampered[10] ^= 1;
  const badCache = { A: { digest: modA.digest, sha256: modA.sha256, dcert: tampered } };
  const corrupt = invokeJson(elabInst, 1, { entry: 'D', modules: diamond, cache: badCache });
  assert.equal(corrupt.ok, false);
  assert.equal(corrupt.code, 'E-CACHE-CORRUPT', JSON.stringify(corrupt));
  passedTests += 2;
  console.log('PASS M5.3 cache: verified hit + E-CACHE-CORRUPT on tampered DCERT');

  // 9b. Module-level outside-wall stops.
  const tainted = 'prelude; offer o (id := 7) : "x"; def s3v [S3@7] : DBool := btrue;';
  for (const c of [
    {
      id: 'module_cycle',
      code: 'E-MODULE-CYCLE',
      req: { entry: 'A', modules: { A: '引 B; prelude; def a : DNat := 0;', B: '引 A; def b : DNat := 0;' } },
    },
    {
      id: 'read_import',
      code: 'E-READ-IMPORT',
      req: {
        entry: 'Main',
        modules: {
          Obs: 'prelude; reading obs (id := 9) : "trace"; def o : DBool := btrue;',
          Main: '引 Obs; theorem t : DEq DBool btrue btrue := by { rfl };',
        },
      },
    },
    {
      id: 'taint_drop',
      code: 'E-FW2-TAINT-DROP',
      req: {
        entry: 'Main',
        modules: { Tainted: tainted, Main: '引 Tainted [S1]; theorem t : DEq DBool btrue btrue := by { rfl };' },
      },
    },
  ]) {
    const res = invokeJson(elabInst, 1, c.req);
    assert.equal(res.ok, false, `${c.id} must fail`);
    assert.equal(res.code, c.code, `${c.id}: ${JSON.stringify(res)}`);
    passedTests++;
    console.log(`PASS M5.3 outside-wall [${c.id}]: code=${res.code}`);
  }
  const honest = invokeJson(elabInst, 1, {
    entry: 'Main',
    modules: { Tainted: tainted, Main: '引 Tainted [S3@7]; theorem t : DEq DBool btrue btrue := by { rfl };' },
  });
  replay('m53_honest_taint_ack', honest);
  assert.equal(honest.modules.find((m) => m.name === 'Main').taint.stratum, 'S3');

  // 9c. Single-source M5.3 constructs.
  for (const c of [
    {
      id: 'm53_struct_en',
      source: `prelude;
struct Point where { x : DNat; y : DNat };
theorem px : DEq DNat (Point.x (Point.mk 3 4)) 3 := by { rfl };`,
    },
    {
      id: 'm53_struct_wen',
      source: `序;
构 偶 (甲 : Type) 曰 { 首 : 甲; 次 : 甲 };
律 首真 [理] : «偶.首» («偶.mk» btrue bfalse) 同于 btrue := 证 { 自反 };`,
    },
    {
      id: 'm53_class_instance',
      source: `prelude;
class Pointed (A : Type) where { pt : A };
struct Box (A : Type) where { unbox : A };
instance natPointed : Pointed DNat := Pointed.mk 5;
instance boxPointed {A : Type} [Pointed A] : Pointed (Box A) := Pointed.mk (Box.mk Pointed.pt);
theorem boxed : DEq DNat (Box.unbox (Pointed.pt : Box DNat)) 5 := by { rfl };`,
    },
    {
      id: 'm53_have_calc_simp',
      source: `prelude;
theorem calc_t : forall (a b c : DNat), a = b -> b = c -> a = c := by {
  intro a b c hab hbc;
  calc [ a = b := hab; _ = c := hbc ];
};
theorem have_t : forall (P Q : Prop), P -> (P -> Q) -> Q := by {
  intro P Q hp hpq;
  have hq : Q := hpq hp;
  exact hq;
};
theorem simp_t : forall (n : DNat), dadd 0 n = n := by { intro n; simp; };`,
    },
    {
      id: 'm53_smt_wen',
      source: `序;
律 二加三 [理] : dadd 2 3 同于 5 := 证 { 算 };`,
    },
    {
      id: 'm53_smt_en',
      source: `prelude;
theorem smt_ne : ~(dadd 2 2 = 5) := by { smt };
theorem smt_bool : forall (b : DBool), DOr (b = btrue) (b = bfalse) := by { smt };`,
    },
  ]) {
    replay(c.id, invokeJson(elabInst, 1, { source: c.source, export_lean4: true }));
  }

  // 9d. Instance and 算 walls.
  for (const c of [
    {
      id: 'instance_ambiguous',
      verdict: 'WALL_INSTANCE_AMBIGUOUS',
      code: 'WALL_INSTANCE_AMBIGUOUS',
      source: `prelude;
class Pointed (A : Type) where { pt : A };
instance natA : Pointed DNat := Pointed.mk 7;
instance natB : Pointed DNat := Pointed.mk 8;
theorem amb : DEq DNat Pointed.pt 7 := by { rfl };`,
    },
    {
      id: 'instance_depth',
      verdict: 'WALL_INSTANCE_DEPTH',
      code: 'WALL_INSTANCE_DEPTH',
      source: `prelude;
class Loop (A : Type) where { v : A };
instance loopI {A : Type} [Loop A] : Loop A := Loop.mk Loop.v;
theorem lp : DEq DNat Loop.v 0 := by { rfl };`,
    },
    {
      id: 'smt_counter_model',
      verdict: 'WALL_UNDECIDABLE_DELEGATE',
      code: 'WALL_UNDECIDABLE_DELEGATE',
      source: 'prelude; theorem f : dadd 2 2 = 5 := by { smt };',
    },
    {
      id: 'smt_open_dnat',
      verdict: 'WALL_UNDECIDABLE_DELEGATE',
      code: 'WALL_UNDECIDABLE_DELEGATE',
      source: 'prelude; theorem g : forall (n : DNat), dadd n 0 = n := by { smt };',
    },
  ]) {
    const res = invokeJson(elabInst, 1, { source: c.source });
    assert.equal(res.ok, false, `${c.id} must fail`);
    assert.equal(res.verdict, c.verdict, `${c.id}: ${JSON.stringify(res)}`);
    assert.equal(res.code, c.code, `${c.id}: ${JSON.stringify(res)}`);
    passedTests++;
    console.log(`PASS M5.3 outside-wall [${c.id}]: verdict=${res.verdict}`);
  }
}

// --- 10. Tri-Surface (文 / 中文骨架 / EN ASCII) 100% Parity & 14 Chinese Skeleton Keywords ---
{
  const verifyCase = (label, res, expectedStratum, expectedOffers) => {
    assert.equal(res.ok, true, `${label}: ${JSON.stringify(res)}`);
    assert.equal(res.verdict, 'PROVED_VERIFIED', label);
    assert.equal(res.root_eff.stratum, expectedStratum, label);
    assert.deepEqual(res.root_eff.offers, expectedOffers, label);
    const certBuf = Buffer.from(res.dcert);
    const goalBuf = Buffer.from(res.goal_dcert);
    const kver = verifyInKernelWasm(certBuf, goalBuf);
    assert.equal(kver.ok, true, `${label} kernel: ${JSON.stringify(kver)}`);
    assert.equal(kver.root_id, res.root_id, label);
    const kexp = exportLeanInKernelWasm(certBuf);
    if (expectedStratum === 'S1') {
      assert.equal(kexp.ok, true, `${label} export`);
      assert.match(kexp.lean4, /^#print axioms /m, label);
    } else {
      assert.equal(kexp.ok, false, `${label} non-S1 export must be rejected`);
      assert.equal(kexp.code, 'E-FW2-TAINT-DROP', label);
      assert.equal(res.lean4 ?? null, null, `${label} elab must omit lean4 on non-S1`);
    }
    return goalBuf.toString('hex');
  };

  // 10a. Direct 3-surface (wen / zh / en) self-contained op=1 roundtrips
  const directTriSuites = [
    {
      id: 'tri_inductive_where_have_if_pre',
      expectedStratum: 'S1',
      expectedOffers: [],
      wen: `
序;
型 Flag : Type 曰 | ok : Flag;
律 flag_t : 前[DTrue] ⊩ 若 Flag 则 凡 (x : Flag), DEq Flag x x := 证 {
  引 h _ x;
  得 y : Flag := x;
  自反;
};
`,
      zh: `
引入序;
归纳 Flag : Type 其中 | ok : Flag;
定理 flag_t : 前提[DTrue] ⊩ 如果 Flag 则 凡 (x : Flag), DEq Flag x x := 以证 {
  引入 h _ x;
  既得 y : Flag := x;
  同反;
};
`,
      en: `
prelude;
inductive Flag : Type where | ok : Flag;
theorem flag_t : pre[DTrue] |- if Flag 则 forall (x : Flag), DEq Flag x x := by {
  intro h _ x;
  have y : Flag := x;
  rfl;
};
`,
    },
    {
      id: 'tri_struct_class_instance',
      expectedStratum: 'S1',
      expectedOffers: [],
      wen: `
序;
类 Pointed (A : Type) 曰 { pt : A };
构 Box (A : Type) 曰 { unbox : A };
例 natPointed : Pointed DNat := Pointed.mk 5;
律 boxed : DEq DNat Pointed.pt 5 := 证 { 自反 };
`,
      zh: `
引入序;
型类 Pointed (A : Type) 其中 { pt : A };
结构 Box (A : Type) 其中 { unbox : A };
实例 natPointed : Pointed DNat := Pointed.mk 5;
定理 boxed : DEq DNat Pointed.pt 5 := 以证 { 同反 };
`,
      en: `
prelude;
class Pointed (A : Type) where { pt : A };
struct Box (A : Type) where { unbox : A };
instance natPointed : Pointed DNat := Pointed.mk 5;
theorem boxed : DEq DNat Pointed.pt 5 := by { rfl };
`,
    },
    {
      id: 'tri_have_calc_smt',
      expectedStratum: 'S1',
      expectedOffers: [],
      wen: `
序;
律 t_hcs (P Q : 命) (a b c : DNat) (hp : P) (hpq : P → Q) (hab : a 同于 b) (hbc : b 同于 c) : DAnd Q (DAnd (a 同于 c) (dadd 2 3 同于 5)) := 证 {
  得 hq : Q := hpq hp;
  得 h_eq : a 同于 c := 证 { 链 [ a 同于 b := hab; _ 同于 c := hbc ] };
  得 h_smt : dadd 2 3 同于 5 := 证 { 算 };
  确 (DAnd.conj hq (DAnd.conj h_eq h_smt));
};
`,
      zh: `
引入序;
定理 t_hcs (P Q : 命题) (a b c : DNat) (hp : P) (hpq : P → Q) (hab : a 同于 b) (hbc : b 同于 c) : DAnd Q (DAnd (a 同于 c) (dadd 2 3 同于 5)) := 以证 {
  既得 hq : Q := hpq hp;
  既得 h_eq : a 同于 c := 以证 { 等链 [ a 同于 b := hab; _ 同于 c := hbc ] };
  既得 h_smt : dadd 2 3 同于 5 := 以证 { 机算 };
  确证 (DAnd.conj hq (DAnd.conj h_eq h_smt));
};
`,
      en: `
prelude;
theorem t_hcs (P Q : Prop) (a b c : DNat) (hp : P) (hpq : P -> Q) (hab : a = b) (hbc : b = c) : DAnd Q (DAnd (a = c) (dadd 2 3 = 5)) := by {
  have hq : Q := hpq hp;
  have h_eq : a = c := by { calc [ a = b := hab; _ = c := hbc ] };
  have h_smt : dadd 2 3 = 5 := by { smt };
  exact (DAnd.conj hq (DAnd.conj h_eq h_smt));
};
`,
    },
    {
      id: 'tri_offer_let_s2',
      expectedStratum: 'S2',
      expectedOffers: [1],
      wen: `
序;
愿 shengsheng (id := 1) : "open";
函 s2v [S2@1] : DBool := btrue;
律 t_s2 [S2@1] : DEq DBool btrue btrue := 证 {
  得 h_s2 : DEq DBool btrue btrue := (令 _ := s2v in DEq.refl btrue);
  确 h_s2;
};
`,
      zh: `
引入序;
愿景 shengsheng (id := 1) : "open";
定义 s2v [S2@1] : DBool := btrue;
定理 t_s2 [S2@1] : DEq DBool btrue btrue := 以证 {
  既得 h_s2 : DEq DBool btrue btrue := (设 _ := s2v in DEq.refl btrue);
  确证 h_s2;
};
`,
      en: `
prelude;
offer shengsheng (id := 1) : "open";
def s2v [S2@1] : DBool := btrue;
theorem t_s2 [S2@1] : DEq DBool btrue btrue := by {
  have h_s2 : DEq DBool btrue btrue := (let _ := s2v in DEq.refl btrue);
  exact h_s2;
};
`,
    },
  ];

  for (const tc of directTriSuites) {
    const goalHexes = [];
    for (const surface of ['wen', 'zh', 'en']) {
      const res = invokeJson(elabInst, 1, { source: tc[surface], export_lean4: true });
      goalHexes.push(verifyCase(`${tc.id}[${surface}]`, res, tc.expectedStratum, tc.expectedOffers));
    }
    assert.equal(goalHexes[0], goalHexes[1], `${tc.id}: wen vs zh goal_dcert`);
    assert.equal(goalHexes[1], goalHexes[2], `${tc.id}: zh vs en goal_dcert`);
    passedTests += 3;
    console.log(`PASS 3-surface [${tc.id}]: wen / zh / en identical goal_dcert & kernel verified`);
  }

  // 10b. Non-M5.3 3-surface proofs: wen & en via daoli-goal, zh skeleton via caller goal_dcert (op=1 + op=5)
  const goalGuidedTriSuites = [
    {
      id: 'tri_modus_ponens_prop_apply',
      wen: `序; 律 mp : 凡 (P Q : 命), (P → Q) → P → Q := 证 { 引 P Q hpq hp; 施 hpq; 确 hp; };`,
      en: `prelude; theorem mp : forall (P Q : Prop), (P -> Q) -> P -> Q := by { intro P Q hpq hp; apply hpq; exact hp; };`,
      zhThm: `定理 mp : 凡 (P Q : 命题), (P → Q) → P → Q := 以证 { 引入 P Q hpq hp; 施用 hpq; 确证 hp; };`,
      zhTac: `以证 { 引入 P Q hpq hp; 施用 hpq; 确证 hp; }`,
    },
    {
      id: 'tri_nat_ind_rfl_rw',
      wen: `序; 律 add_zero_right : 凡 (n : DNat), dadd n 0 同于 n := 证 { 引 n; 归 n; 自反; 改写 ih; 自反; };`,
      en: `prelude; theorem add_zero_right : forall (n : DNat), dadd n 0 = n := by { intro n; induction n; rfl; rw ih; rfl; };`,
      zhThm: `定理 add_zero_right : 凡 (n : DNat), dadd n 0 同于 n := 以证 { 引入 n; 归纳证 n; 同反; 重写 ih; 同反; };`,
      zhTac: `以证 { 引入 n; 归纳证 n; 同反; 重写 ih; 同反; }`,
    },
    {
      id: 'tri_unify_and_pre',
      wen: `序; 律 pre_unify : 前[DTrue] ⊩ 凡 (x : DNat), DEq DNat x x := 证 { 引 h x; 合一 x 与 x; 自反; };`,
      en: `prelude; theorem pre_unify : pre[DTrue] |- forall (x : DNat), DEq DNat x x := by { intro h x; unify x with x; rfl; };`,
      zhThm: `定理 pre_unify : 前提[DTrue] ⊩ 凡 (x : DNat), DEq DNat x x := 以证 { 引入 h x; 统一 x 与 x; 同反; };`,
      zhTac: `以证 { 引入 h x; 统一 x 与 x; 同反; }`,
    },
  ];

  for (const tc of goalGuidedTriSuites) {
    const wenRes = invokeJson(elabInst, 1, { source: tc.wen, export_lean4: true });
    const enRes = invokeJson(elabInst, 1, { source: tc.en, export_lean4: true });
    const wenGoal = verifyCase(`${tc.id}[wen]`, wenRes, 'S1', []);
    const enGoal = verifyCase(`${tc.id}[en]`, enRes, 'S1', []);
    assert.equal(wenGoal, enGoal, `${tc.id}: wen vs en goal_dcert`);

    const zhThmRes = invokeJson(elabInst, 1, {
      source: tc.zhThm,
      goal_dcert: enRes.goal_dcert,
      export_lean4: true,
    });
    verifyCase(`${tc.id}[zh_thm]`, zhThmRes, 'S1', []);

    const goalBuf = Buffer.from(enRes.goal_dcert);
    const frame5 = Buffer.concat([u32le(goalBuf.length), goalBuf, Buffer.from(tc.zhTac, 'utf8')]);
    const zhTacRes = invokeJson(elabInst, 5, frame5);
    verifyCase(`${tc.id}[zh_tac]`, zhTacRes, 'S1', []);

    passedTests += 4;
    console.log(`PASS 3-surface [${tc.id}]: wen / zh(thm+tac) / en kernel verified`);
  }

  for (const neg of [
    {
      id: 'zh_skeleton_offer_lean_anchor',
      verdict: 'REJECTED',
      code: 'E-FW2-OFFER-LEAN-ANCHOR',
      source: '引入序; 愿景 bad_offer (id := 3) [形式锚] : "smuggled"; 定理 dummy : DTrue := DTrue.intro;',
    },
    {
      id: 'zh_skeleton_reading_import',
      verdict: 'REJECTED',
      code: 'E-READ-IMPORT',
      source: '引入序; 解读 obs (id := 9) : "empirical trace"; 定义 u_leak [S1] : DBool := obs;',
    },
    {
      id: 'zh_skeleton_let_s3_smuggle',
      verdict: 'REJECTED',
      code: 'E-FW2-TAINT-DROP',
      source: '引入序; 定义 s3_val [S3@7] : DBool := btrue; 定理 smuggle [S1] : DEq DBool btrue btrue := 以证 { 确证 (设 _ := s3_val in DEq.refl btrue); };',
    },
    {
      id: 'zh_skeleton_non_miller_unify',
      verdict: 'WALL_UNDECIDABLE_DELEGATE',
      code: 'E-ELAB-HIGHER-ORDER-UNIFICATION',
      source: '引入序; 定理 ho_fail : 凡 (x : DNat), DNat := 以证 { 引入 x; 统一 ((_ : DNat -> DNat) (DNat.succ DNat.zero)) 与 (DNat.succ DNat.zero); 确证 x; };',
    },
  ]) {
    const res = invokeJson(elabInst, 1, { source: neg.source });
    assert.equal(res.ok, false, `${neg.id} must fail`);
    assert.equal(res.verdict, neg.verdict, `${neg.id}: ${JSON.stringify(res)}`);
    assert.equal(res.code, neg.code, `${neg.id}: ${JSON.stringify(res)}`);
    passedTests++;
    console.log(`PASS 3-surface outside-wall [${neg.id}]: verdict=${res.verdict} code=${res.code}`);
  }
}

console.log(`\nALL ${passedTests} WASM ELAB + KERNEL REPLAY CHECKS PASSED.`);
