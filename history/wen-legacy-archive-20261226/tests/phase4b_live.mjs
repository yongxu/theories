// Empirical witnesses for the Phase 4B theorems. Each observation below comes
// from an instantiated release module or a compiler built by it in memory.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { homedir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { bundle } from '../history/wen3-archive/wen-compiler/bundle.mjs';
import { checkCapturedBinder, compile, load } from './stage0_helpers.mjs';

const decoder = new TextDecoder('utf-8', { fatal: true });
const json = (bytes) => JSON.parse(decoder.decode(bytes));
const clean = { stratum: 'S1', offers: [], eff_vars: [] };
const withOffer = (offer) => ({ stratum: 'S2', offers: [offer], eff_vars: [] });

// The self-hosted compiler is itself a Stage 0 output. Calling its audit op
// lets us observe an erased proof's effect even if its code has disappeared.
function wenAudit(instance, program) {
  const bytes = Buffer.from(program);
  instance.daoli_reset();
  const ptr = instance.daoli_alloc(bytes.length) >>> 0;
  new Uint8Array(instance.memory.buffer, ptr, bytes.length).set(bytes);
  const result = BigInt.asUintN(64, instance.daoli_invoke(2, ptr, bytes.length));
  return json(new Uint8Array(instance.memory.buffer, Number(result >> 32n), Number(result & 0xffffffffn)));
}

const mutations = [
  {
    site: 'closure capture',
    source: 'fn main() -> i64 {let x=taint(9,40);let k=lam(y:i64){return add(x,y);};return k(2);}',
    from: 'Local(n,s,若(retained,freshReg(f),0),e,fl,inside)',
    to: 'Local(n,s,若(retained,freshReg(f),0),NoOffers,fl,inside)',
    // The parent still sees the defining let. Inspect the lifted worker here.
    select: (audit) => audit.functions.find((fn) => fn.captures === 1 && fn.name !== audit.entry),
    offer: 9,
  },
  {
    site: 'dead let',
    source: 'fn main() -> i64 {let h=taint(7,proof);return 42;}',
    from: 'offerUnion(e,valueEff(result)),valueStream(result)',
    to: '若(freeIn(body,n),offerUnion(e,valueEff(result)),valueEff(result)),valueStream(result)',
    select: (audit) => audit.functions.find((fn) => fn.name === audit.entry),
    offer: 7,
  },
  {
    site: 'erased proof argument',
    source: 'fn keep(x:i64,h:True) -> i64 {return x;} fn main() -> i64 {return keep(42,taint(8,proof));}',
    from: 'Reg(valueReg(v),rs)),offerUnion(valueEff(v),eff)',
    to: 'Reg(valueReg(v),rs)),若(erase,eff,offerUnion(valueEff(v),eff))',
    select: (audit) => audit.functions.find((fn) => fn.name === audit.entry),
    offer: 8,
  },
];

function checkLowering(stage0) {
  checkCapturedBinder(stage0);
  const compilerSource = bundle();
  const baseline = compile(stage0, compilerSource).e;
  for (const { site, source, from, to, select, offer } of mutations) {
    assert.equal(compilerSource.split(from).length, 2, site + ' source anchor');
    const rustAudit = json(stage0.call(3, source));
    assert.deepEqual(select(rustAudit)?.anf_eff, withOffer(offer), 'Stage 0 ' + site);
    assert.deepEqual(select(wenAudit(baseline, source))?.anf_eff, withOffer(offer), '文 ' + site);
    const mutant = compile(stage0, compilerSource.replace(from, to)).e;
    assert.deepEqual(select(wenAudit(mutant, source))?.anf_eff, clean, 'mutated 文 ' + site);
    assert.equal(compile(stage0, source).e.run(), 42n);
    console.log(`PASS ${site}: Stage 0 and 文 retained offer ${offer}, mutated 文 lost it`);
  }
  // The Phase 4B JSON entry also admits taint on a binder's type. The RHS
  // and body here have no offers of their own and the binder is unused.
  const term = (node) => ({ tag: 'Term', node });
  const nat = named('Nat');
  const annotated = { stratum: 'S2', offers: [17], eff_vars: [2] };
  const literal = term({ tag: 'Rat', num: '42', den: '1' });
  const module = {
    schema_id: 'prc-zh-grammar-v1', version: 1, phase4b_hooks: [{
      tag: 'FunctionDecl', id: 'main', totality: 'total', params: [], ret: nat,
      body: term({ tag: 'Let', ty: { ...nat, effect: annotated }, value: literal, body: literal }),
    }],
  };
  const audit = json(stage0.call(3, JSON.stringify(module)));
  assert.deepEqual(audit.functions?.find((fn) => fn.name === audit.entry)?.anf_eff, annotated);
  const pure = 'fn main() -> i64 {return add(40,2);}';
  for (const audit of [json(stage0.call(3, pure)), wenAudit(baseline, pure)]) {
    assert.deepEqual(audit.functions.find((fn) => fn.name === audit.entry)?.anf_eff, clean);
  }
  console.log('PASS binder type offer and effect variable in Stage 0, clean S1 in Stage 0 and 文');
}

const named = (id) => ({ tag: 'NamedTy', id });
const decl = (id, ty, kind = 'other') => ({ id, ty: named(ty), kind, aliases: [] });
const glyph = (spelling) => ({ namespace: 'glyph', spelling });

// Run the standalone algorithms on fresh arguments without an intermediate
// fixture generator. Numeric tables avoid host-language Unicode escaping.
function evaluateTable(stem, declarations, expression) {
  const proof = readFileSync(new URL(`../proofs/${stem}.lean`, import.meta.url), 'utf8');
  const lean = join(homedir(), '.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/lean');
  const prefix = 'PHASE4B_TABLE ';
  const query = `#eval IO.println ("${prefix}" ++ toString (${expression}))`;
  const replay = spawnSync(lean, ['-DwarningAsError=true', '--stdin'], {
    input: [proof, declarations, query].join('\n'), encoding: 'utf8', maxBuffer: 8 * 1024 * 1024,
  });
  if (replay.error) throw replay.error;
  const output = replay.stdout.split('\n');
  assert.equal(replay.status, 0, output.filter((line) => !line.startsWith(prefix)).join('\n') + replay.stderr);
  const lines = output.filter((line) => line.startsWith(prefix));
  assert.equal(lines.length, 1, stem + ' sample table');
  return JSON.parse(lines[0].slice(prefix.length));
}

function checkSurfaces(core) {
  const hide = {
    id: 'hide', aliases: [glyph('蔽')], kind: 'action', subject_views: ['agent'],
    ty: { tag: 'FnTy', params: ['agent', 'patient'].map((role) => ({ role, ty: named('Obj.Person') })),
      ret: named('Prop') },
  };
  const declarations = [
    decl('P', 'Prop', 'proposition'), decl('v0', 'Prop', 'proposition'),
    decl('L', 'Live'), decl('q', 'Summary'), decl('n', 'Scale'), decl('m', 'Scale'),
    { ...decl('person', 'Class.Person', 'entity'), aliases: [glyph('人')] }, hide,
  ];
  const ordinary = { declarations };
  const ambiguous = { declarations: [...declarations.slice(0, -1), { ...hide, subject_views: ['agent', 'patient'] }] };

  // Build exact PRC2 ASTs independently using the public role-tagged format.
  const prop = (node) => ({ tag: 'Prop', node });
  const term = (node) => ({ tag: 'Term', node });
  const global = (id) => ({ tag: 'Global', id });
  const call = (id, bindings) => prop({
    tag: 'Apply', fn: term(global(id)), bindings: bindings.map(([role, value]) => ({ role, value })),
  });
  const quantified = (body) => prop({ tag: 'Quant', domain: named('Prop'), universal: true, body });
  const iff = (left, right) => call('core.iff', [['left', left], ['right', right]]);
  const neg = (p) => call('core.not', [['pred', p]]);
  const rational = (num) => term({ tag: 'Rat', num, den: '1' });
  const p = prop(global('P'));
  const free = prop(global('v0'));
  const bound = prop({ tag: 'Bound', index: 0 });
  const samples = [
    { expr: '.p', ast: p },
    { expr: '(.all (.iff (.neg .bound) (.all (.iff .globalV0 .bound))))',
      ast: quantified(iff(neg(bound), quantified(iff(free, bound)))) },
    { expr: '(.iff (.all .globalV0) (.iff .p (.neg .p)))',
      ast: iff(quantified(free), iff(p, neg(p))) },
    { expr: '.agentReading', mode: 'productive',
      ast: call('core.subj.agent', [['subject', term(global('person'))], ['pred', term(global('hide'))]]) },
    { expr: '.exactSummary', ast: call('core.exact_summary', [['live', term(global('L'))], ['summary', term(global('q'))]]) },
    { expr: '.leN', ast: call('core.le', [['scale', term(global('n'))], ['left', rational('0')], ['right', rational('1')]]) },
  ];
  const positives = samples.flatMap((sample) => ['Math', 'Zh', 'Ascii'].map((style) => ({
    ...sample, style, scope: 'standardScope', mode: sample.mode ?? 'ordinary',
  })));
  const negative = [
    { scope: 'staleBinder', expr: '(.all .globalV0)', ast: quantified(bound), style: 'Ascii' },
    { scope: 'ambiguousVoice', expr: '.agentReading', style: 'Zh', mode: 'productive', error: 'E-CONSTR-AMBIG' },
    { scope: 'duplicateRole', expr: '.exactSummary', style: 'Ascii', error: 'E-ROLE-DUP' },
    { scope: 'bareIff', expr: '(.iff (.iff .p .p) .p)', style: 'Ascii', error: 'E-SYNTAX' },
    { scope: 'bareScale', expr: '.leN', style: 'Ascii', error: 'E-SCALE' },
  ];
  const all = [...positives, ...negative];
  const data = all.map(({ style, scope, mode, expr }) =>
    `sampleSurface .${style} ${scope} .${mode ?? 'ordinary'} ${expr}`).join(',\n');
  const typed = samples.map(({mode, expr}) => `
example : CanonicalRepresentable standardScope .${mode ?? 'ordinary'} (some .prop) ${expr} := by
  refine ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro style
  cases style <;> decide`).join('\n');
  const output = evaluateTable('TriSurfaceRoundtrip', `open TriSurfaceRoundtrip
${typed}
private def sampleSurface (s : Surface) (g : Scope) (mode : EntryMode) (e : Expr) : List Nat :=
  match print_S s g mode e with
  | .ok txt => fuel_bound txt :: (String.ofList txt).toUTF8.data.toList.map UInt8.toNat
  | .error _ => []`, `[\n${data}]`);
  assert.equal(output.length, all.length);
  let sameSpelling = 0;
  for (const [i, sample] of all.entries()) {
    const [fuel, ...bytes] = output[i];
    const label = sample.scope + ' ' + sample.style + ' ' + sample.expr;
    assert.ok(bytes.length && bytes.every((b) => Number.isInteger(b) && b >= 0 && b <= 255), label);
    assert.equal(fuel, 64 + 16 * bytes.length, label);
    const request = {
      source: decoder.decode(Uint8Array.from(bytes)), fuel, expected_type: named('Prop'),
      scope: sample.scope === 'ambiguousVoice' ? ambiguous : ordinary,
      entry: sample.mode === 'productive' ? 'productive' : 'expr',
    };
    const parse = (req) => json(core.call(1, JSON.stringify(req)));
    const result = parse(request);
    if (sample.error) {
      assert.equal(result.error?.code, sample.error, label);
      if (sample.error === 'E-CONSTR-AMBIG') {
        assert.deepEqual(result.error.readings, [['subject_pred', 'agent', 'agent'], ['subject_pred', 'patient', 'patient']]);
      }
    } else {
      assert.deepEqual(result.ok?.ast, sample.ast, label + ' ' + JSON.stringify(result.error));
      if (i < positives.length && result.ok[sample.style.toLowerCase()] === request.source) sameSpelling++;
    }
    if (sample.scope === 'standardScope' && sample.expr === '.p') {
      assert.equal(fuel, 80);
      assert.equal(parse({ ...request, fuel: fuel - 1 }).error?.code, 'E-LIMIT');
    }
  }
  console.log('PASS Lean print_S → core WASM (18 typed ASTs across 3 surfaces, PR1–PR5 witnesses, fuel 80/79)');
  console.log(`Core canonical reprinting reproduced ${sameSpelling}/${positives.length} Lean spellings byte for byte`);
}

function u32(n) {
  const bytes = Buffer.alloc(4);
  bytes.writeUInt32LE(n);
  return bytes;
}

function verify(kernel, proof, goal) {
  const frame = Buffer.concat([Buffer.alloc(16), u32(proof.length), proof, u32(goal.length), goal]);
  return json(kernel.call(1, frame));
}

function checkFinite(core, kernel) {
  const emit = (edges, predicate) => json(core.call(6, JSON.stringify({ n: predicate.length, edges, predicate })));
  const models = [
    emit([[0, 1]], [true, false]),
    emit([[0, 0], [0, 1]], [true, false]),  // Same refuting edge, different relation.
    emit([[1, 0]], [false, true]),
  ];
  assert.equal(emit([[0, 1]], [true, true]).error?.code, 'E-CERT:NO-REFUTATION');
  assert.equal(emit([[0, 2]], [true, false]).error?.code, 'E-INDEX');
  for (const [i, model] of models.entries()) {
    assert.equal(model.verdict, 'REFUTED');
    assert.deepEqual(model.edge, i === 2 ? [1, 0] : [0, 1]);
    const proof = Buffer.from(model.certificate);
    assert.deepEqual(proof.subarray(0, 6), Buffer.from('DCERT\x01'));
    const hash = createHash('sha256').update(proof.subarray(0, -32)).digest('hex');
    assert.equal(proof.subarray(-32).toString('hex'), hash);
    for (const [j, target] of models.entries()) {
      const result = verify(kernel, proof, Buffer.from(target.goal));
      if (i === j) {
        assert.equal(result.ok, true, JSON.stringify(result));
        assert.equal(result.sha256, hash);
      } else {
        assert.equal(result.ok, false);
        assert.equal(result.code, 'E-CERT-ROOT-MISMATCH');
      }
    }
  }
  console.log('PASS finite Modal core → kernel WASM (3 accepted, 6 E-CERT-ROOT-MISMATCH)');
}

// Evaluate the formal emitter directly. No stored certificate or native fixture
// generator intervenes between the theorem's byte list and kernel WASM.
function checkFormalBytes(kernel) {
  const tables = evaluateTable('FiniteWitnessSoundness', '', `
    [FiniteWitness.sampleBundles, FiniteWitness.sameTemplateBundles].map fun table =>
      table.map fun (proof, goal) => [proof.map UInt8.toNat, goal.map UInt8.toNat]`);
  assert.deepEqual(tables.map((t) => t.length), [7, 2]);
  const [bundles, sameTemplate] = tables.map((table) => table.map((pair) => {
    assert.equal(pair.length, 2);
    return pair.map((field) => {
      assert.ok(Array.isArray(field) && field.length > 40);
      assert.ok(field.every((n) => Number.isInteger(n) && n >= 0 && n <= 255));
      const bytes = Buffer.from(field);
      assert.deepEqual(bytes.subarray(0, 6), Buffer.from('DCERT\x01'));
      assert.deepEqual(bytes.subarray(-32), createHash('sha256').update(bytes.subarray(0, -32)).digest());
      return bytes;
    });
  }));
  for (const table of [bundles, sameTemplate]) {
    for (const [i, [bytes]] of table.entries()) {
      for (const [j, [, goal]] of table.entries()) {
        const result = verify(kernel, bytes, goal);
        if (i === j) {
          assert.equal(result.ok, true, 'finite instance ' + i + ' ' + JSON.stringify(result));
        } else {
          assert.equal(result.ok, false);
          assert.equal(result.code, 'E-CERT-ROOT-MISMATCH', 'finite instance ' + i + ' paired with ' + j);
        }
      }
    }
  }
  const rowScript = new URL('../scripts/finite_rows.py', import.meta.url);
  const rows = spawnSync('python3', ['-B', fileURLToPath(rowScript)], {
    encoding: 'utf8', maxBuffer: 8 * 1024 * 1024,
  });
  if (rows.error) throw rows.error;
  assert.equal(rows.status, 0, rows.stderr);
  const cases = JSON.parse(rows.stdout);
  const counts = Array(7).fill(0);
  const keys = new Set();
  for (const [i, [kind, mask, proofBytes, goalBytes]] of cases.entries()) {
    const key = `${kind}/${mask}`;
    assert.ok(!keys.has(key), 'duplicate finite model ' + key);
    keys.add(key);
    assert.ok(Number.isInteger(kind) && kind >= 5 && kind <= 11);
    counts[kind - 5]++;
    const actual = verify(kernel, Buffer.from(proofBytes), Buffer.from(goalBytes));
    assert.equal(actual.ok, true, key + ' ' + JSON.stringify(actual));
    const nextGoal = cases[(i + 1) % cases.length][3];
    const swapped = verify(kernel, Buffer.from(proofBytes), Buffer.from(nextGoal));
    assert.equal(swapped.code, 'E-CERT-ROOT-MISMATCH', 'neighboring goal for ' + key);
  }
  assert.deepEqual(counts, [1, 1, 1, 31, 37, 1, 1]);
  console.log('PASS exhaustive finite rows → kernel WASM (73 accepted, 73 neighboring goal mismatches)');
  // The last measured bit in this Modal proof is p(right) = false. The
  // closed two-lambda proof and 32-byte trailer follow that bit. Change its
  // constructor and re-checksum the payload while keeping the original goal.
  const [modal, modalGoal] = bundles[0];
  const corrupted = Buffer.from(modal);
  const trailer = 52 + 32;
  const lastArgument = corrupted.subarray(-trailer - 13, -trailer);
  assert.deepEqual(lastArgument, Buffer.concat([Buffer.of(2), u32(2), u32(0), u32(0)]));
  lastArgument.writeUInt32LE(3, 1);
  createHash('sha256').update(corrupted.subarray(0, -32)).digest().copy(corrupted, corrupted.length - 32);
  const rejection = verify(kernel, corrupted, modalGoal);
  assert.equal(rejection.ok, false);
  assert.equal(rejection.code, 'E-KERNEL-TYPE-MISMATCH');
  console.log('PASS seven formal emitter samples → kernel WASM (7 accepted, 42 E-CERT-ROOT-MISMATCH)');
  console.log('PASS same-template measured clocks bound to distinct roots (2 accepted, 2 E-CERT-ROOT-MISMATCH)');
  console.log('PASS re-checksummed false Modal witness rejected with E-KERNEL-TYPE-MISMATCH');
  return cases;
}

export async function verifyLive() {
  assert.equal(process.version, 'v23.11.0');
  checkLowering(load('daoli_stage0_wasm'));
  const core = load('daoli_core_wasm');
  checkSurfaces(core);
  const kernel = load('daoli_kernel_wasm');
  checkFinite(core, kernel);
  return checkFormalBytes(kernel);
}
