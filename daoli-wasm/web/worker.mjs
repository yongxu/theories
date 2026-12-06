// Shared browser/Node handler (`PRC6` M4.3). Every computation uses the live independent zero-import WASM modules.
const utf8 = new TextEncoder();
const decoder = new TextDecoder('utf-8', { fatal: true });

function decodeBase64(b64) {
  if (typeof Buffer !== 'undefined') return new Uint8Array(Buffer.from(b64, 'base64'));
  const bin = atob(b64);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

const SURFACE_ENTRIES = [
  ['序', '引入序', 'prelude'],
  ['型', '归纳', 'inductive'],
  ['函', '定义', 'fn'],
  ['律', '定理', 'theorem'],
  ['愿', '愿景', 'offer'],
  ['读', '解读', 'reading'],
  ['锚', '形式锚', 'lean_anchor'],
  ['曰', '其中', 'where'],
  ['命', '命题', 'Prop'],
  ['证', '以证', 'by'],
  ['引', '引入', 'intro'],
  ['施', '施用', 'apply'],
  ['确', '确证', 'exact'],
  ['分', '分析', 'cases'],
  ['归', '归纳证', 'induction'],
  ['自反', '同反', 'rfl'],
  ['决', '判定', 'decide'],
  ['改写', '重写', 'rw'],
  ['合一', '统一', 'unify'],
  ['令', '设', 'let'],
  ['若', '如果', 'if'],
  ['配', '匹配', 'match'],
  ['返', '返回', 'return'],
  ['前', '前提', 'pre'],
  ['字节', '字节列', 'bytes'],
  // PRC8 v5 M5.3 declarations and tactics ([文, 中文骨架, EN, ...extra spellings accepted as input]).
  // The 中文骨架 column is a display skeleton like 愿景/解读/命题 above; the elaborator's own
  // spellings (类型类, 结构, 实例, 导入, 化简) are accepted as input and the EN column re-proves.
  ['构', '结构', 'struct', 'structure'],
  ['类', '型类', 'class', '类型类'],
  ['例', '实例', 'instance'],
  ['算', '机算', 'smt'],
  ['化', '化简', 'simp'],
  ['得', '既得', 'have'],
  ['链', '等链', 'calc'],
];

// `引` is one 文 keyword with two readings (`daoli-elab` lexes it as `Kw::Intro`): a top-level
// module import (`引 A;`, M5.3) outside any `{ ... }` block, and the `intro` tactic inside one.
const IMPORT_ENTRY = ['引', '导入', 'import'];

export function projectUnifiedSurface(source, target) {
  const col = target === 'wen' ? 0 : target === 'zh' ? 1 : 2;
  const wordMap = new Map();
  for (const row of SURFACE_ENTRIES) {
    const dst = row[col];
    for (const src of row) {
      if (src !== dst && !wordMap.has(src)) wordMap.set(src, dst);
    }
  }
  const importDst = IMPORT_ENTRY[col];
  for (const src of IMPORT_ENTRY.slice(1)) {
    if (src !== importDst) wordMap.set(src, importDst);
  }
  let depth = 0;
  const symMap = target === 'ascii'
    ? new Map([['→', '->'], ['⊩', '|-'], ['∀', 'forall'], ['∃', 'exists'], ['λ', 'lam']])
    : new Map([['->', '→'], ['|-', '⊩'], ['forall', '∀'], ['exists', '∃'], ['lam', 'λ']]);

  let out = '';
  let i = 0;
  const n = source.length;
  while (i < n) {
    const ch = source[i];
    if (ch === '"') {
      const start = i++;
      while (i < n) {
        if (source[i] === '\\' && i + 1 < n) i += 2;
        else if (source[i] === '"') { i++; break; }
        else i++;
      }
      out += source.slice(start, i);
      continue;
    }
    if ((ch === '/' && source[i + 1] === '/') || (ch === '-' && source[i + 1] === '-') || ch === '#') {
      const start = i;
      while (i < n && source[i] !== '\n') i++;
      out += source.slice(start, i);
      continue;
    }
    if (ch === '/' && source[i + 1] === '*') {
      const start = i;
      i += 2;
      while (i < n) {
        if (source[i] === '*' && source[i + 1] === '/') { i += 2; break; }
        i++;
      }
      out += source.slice(start, i);
      continue;
    }
    if (ch === '{') depth++;
    else if (ch === '}') depth = Math.max(0, depth - 1);
    const two = source.slice(i, i + 2);
    if (symMap.has(two)) { out += symMap.get(two); i += 2; continue; }
    if (symMap.has(ch)) { out += symMap.get(ch); i += 1; continue; }
    const code = ch.charCodeAt(0);
    if ((code >= 65 && code <= 90) || (code >= 97 && code <= 122) || ch === '_') {
      const start = i++;
      while (i < n && /[A-Za-z0-9_]/.test(source[i])) i++;
      const w = source.slice(start, i);
      out += symMap.get(w) ?? wordMap.get(w) ?? w;
      continue;
    }
    if (code >= 0x3400 && code <= 0x9fff) {
      const start = i++;
      while (i < n) {
        const c = source.charCodeAt(i);
        if (c >= 0x3400 && c <= 0x9fff) i++;
        else break;
      }
      const w = source.slice(start, i);
      out += w === '引' && depth === 0 ? importDst : (wordMap.get(w) ?? w);
      continue;
    }
    out += ch;
    i++;
  }
  return out;
}

// `{ entry, modules, cache?, guitu?, export_lean4? }` (object, or JSON text starting with `{`);
// anything else is a single-source request and keeps the v1 behaviour.
export function moduleEnvelope(input) {
  let v = input;
  if (typeof v === 'string') {
    if (!v.trimStart().startsWith('{')) return null;
    try { v = JSON.parse(v); } catch { return null; }
  }
  if (!v || typeof v !== 'object' || Array.isArray(v) || !('modules' in v)) return null;
  return v;
}

const CGG_ENVELOPE_KEYS = new Set(['op', 'payload', 'kind', 'mode']);

// `daoli-cgg` request: `{ op, payload }`, or a flat payload whose shape selects the op —
// Op 14 for an unfolding cert (`kind: 'cgg-unfolding-cert-v1'`, `mode: 'unfolding_cert'` /
// `'verb_transition'`, `bundle`, `unfolding_step`, `trajectory`, `theorem_targets`, or
// `loci` + `couplings`), Op 13 for a `VerbSchema` spec (`kind: 'cgg-verb-schema-v1'`,
// `mode: 'verb_schema'`, `spec`, or `verb`/`name` with `effects`), Op 12 for a `cgg-wall3-v1`
// wire (`ast` / `node` / `wire`).
export function selectCggOp(input) {
  const req = typeof input === 'string' ? JSON.parse(input) : input;
  if (!req || typeof req !== 'object' || Array.isArray(req)) throw new Error('CGG request must be a JSON object');
  if (Number.isInteger(req.op)) {
    const payload = 'payload' in req ? req.payload : Object.fromEntries(Object.entries(req).filter(([k]) => !CGG_ENVELOPE_KEYS.has(k)));
    return { op: req.op, payload };
  }
  const payload = Object.fromEntries(Object.entries(req).filter(([k]) => !CGG_ENVELOPE_KEYS.has(k)));
  if (
    req.kind === 'cgg-unfolding-cert-v1' ||
    req.mode === 'unfolding_cert' ||
    req.mode === 'verb_transition' ||
    'bundle' in req ||
    'unfolding_step' in req ||
    'trajectory' in req ||
    'theorem_targets' in req ||
    ('loci' in req && 'couplings' in req)
  ) {
    return { op: 14, payload };
  }
  if (req.kind === 'cgg-verb-schema-v1' || req.mode === 'verb_schema' || 'spec' in req || (('verb' in req || 'name' in req) && 'effects' in req)) {
    return { op: 13, payload };
  }
  if (req.kind === 'cgg-wall3-v1' || 'ast' in req || 'node' in req || 'wire' in req) {
    return { op: 12, payload };
  }
  throw new Error('Cannot select a CGG op: give { op, payload }, a cgg-wall3-v1 wire (ast), a VerbSchema spec (verb + effects), or an Op 14 unfolding trajectory (unfolding_step / trajectory)');
}

function collectCggLean4(res) {
  if (!res || typeof res !== 'object') return null;
  if (typeof res.lean4 === 'string' && res.lean4.trim()) return res.lean4;
  if (res.lean4 && typeof res.lean4 === 'object') {
    const parts = Object.entries(res.lean4)
      .filter(([, v]) => typeof v === 'string' && v.trim())
      .map(([k, v]) => `-- ${k}\n${v}`);
    if (parts.length) return parts.join('\n\n');
  }
  const thms = res.theorems ?? res.theorem_results;
  if (Array.isArray(thms)) {
    const parts = thms
      .filter((t) => t && typeof t.lean4 === 'string' && t.lean4.trim())
      .map((t) => `-- ${t.theorem ?? t.name ?? 'theorem'}\n${t.lean4}`);
    if (parts.length) return parts.join('\n\n');
  } else if (thms && typeof thms === 'object') {
    const parts = Object.entries(thms)
      .filter(([, t]) => t && typeof t.lean4 === 'string' && t.lean4.trim())
      .map(([k, t]) => `-- ${k}\n${t.lean4}`);
    if (parts.length) return parts.join('\n\n');
  }
  return null;
}

export async function instantiateBufferModule(bytes) {
  const mod = await WebAssembly.compile(bytes);
  if (WebAssembly.Module.imports(mod).length) throw new Error('WASM imports forbidden');
  const e = (await WebAssembly.instantiate(mod)).exports;
  return (op, input) => {
    e.daoli_reset();
    const b = input instanceof Uint8Array ? input : utf8.encode(typeof input === 'string' ? input : JSON.stringify(input));
    const ptr = e.daoli_alloc(b.length) >>> 0;
    new Uint8Array(e.memory.buffer, ptr, b.length).set(b);
    const out = BigInt.asUintN(64, e.daoli_invoke(op, ptr, b.length));
    return new Uint8Array(e.memory.buffer, Number(out >> 32n), Number(out & 0xffffffffn)).slice();
  };
}

export async function createHandler(
  readBytes = async (name) => {
    const r = await fetch(new URL(`./dist/${name}.wasm`, import.meta.url));
    if (!r.ok) throw new Error(`Missing ${name}.wasm. Run web/copy_wasm.mjs first.`);
    return new Uint8Array(await r.arrayBuffer());
  },
) {
  const load = async (name) => instantiateBufferModule(await readBytes(name));
  const [core, kernel, stage0] = await Promise.all(['daoli_core_wasm', 'daoli_kernel_wasm', 'daoli_stage0_wasm'].map(load));
  let stage2;
  let elab;
  let smt;
  let cgg;

  async function selectCompiler(compiler) {
    if (compiler === 'stage0') return stage0;
    if (compiler === 'stage2') return (stage2 ??= load('wen-stage2'));
    throw new Error('Unknown compiler: ' + compiler);
  }
  async function getElab() { return (elab ??= load('daoli_elab_wasm')); }
  async function getSmt() { return (smt ??= load('daoli_smt_wasm')); }
  async function getCgg() { return (cgg ??= load('daoli_cgg_wasm')); }

  const json = (f, op, v) => JSON.parse(decoder.decode(f(op, v)));

  function verify(certificate, goal) {
    const certBytes = certificate instanceof Uint8Array ? certificate : new Uint8Array(certificate);
    const goalBytes = goal instanceof Uint8Array ? goal : new Uint8Array(goal);
    const b = new Uint8Array(24 + certBytes.length + goalBytes.length);
    const dv = new DataView(b.buffer);
    dv.setUint32(16, certBytes.length, true);
    b.set(certBytes, 20);
    dv.setUint32(20 + certBytes.length, goalBytes.length, true);
    b.set(goalBytes, 24 + certBytes.length);
    return json(kernel, 1, b);
  }

  const isDcertBytes = (b) => b.length >= 6 && b[0] === 0x44 && b[1] === 0x43 && b[2] === 0x45 && b[3] === 0x52 && b[4] === 0x54 && b[5] === 0x01;

  // PRC8 v5 M5.3 multi-module `引` envelope: daoli-elab compiles the DAG (op 1 JSON, op 2 raw
  // DCERT); the frozen daoli-kernel then replays the entry DCERT against the op 1 goal bundle.
  function elabModuleGraph(elabMod, envelope) {
    const graphReq = { entry: envelope.entry, modules: envelope.modules };
    if (envelope.cache) graphReq.cache = envelope.cache;
    if (envelope.guitu) graphReq.guitu = envelope.guitu;
    const elabRes = json(elabMod, 1, { ...graphReq, export_lean4: envelope.export_lean4 ?? true });
    if (!elabRes.ok) {
      return {
        ok: false,
        verdict: elabRes.code ?? elabRes.verdict ?? 'E-ELAB-REJECTED',
        entry: envelope.entry,
        elab: elabRes,
        kernel: null,
      };
    }
    const certBytes = elabMod(2, graphReq);
    const goalBytes = new Uint8Array(elabRes.goal_dcert ?? []);
    const kernelVer = isDcertBytes(certBytes) && goalBytes.length ? verify(certBytes, goalBytes) : { ok: false, code: 'E-MISSING-DCERT' };
    const dualOk = Boolean(elabRes.ok && kernelVer.ok);
    const modules = (elabRes.modules ?? []).map(({ dcert, ...rest }) => ({ ...rest, dcert_bytes: Array.isArray(dcert) ? dcert.length : 0 }));
    const cache = Object.fromEntries((elabRes.modules ?? [])
      .filter((m) => Array.isArray(m.dcert) && m.digest && m.sha256)
      .map((m) => [m.name, { digest: m.digest, sha256: m.sha256, dcert: m.dcert }]));
    return {
      ok: dualOk,
      verdict: dualOk ? 'PROVED_DUAL_REFEREE_OK' : (kernelVer.code ?? 'KERNEL_REJECTED'),
      referee_scope: 'independent_dcert_proof_check_against_elaborated_goal',
      elab_verdict: elabRes.verdict,
      entry: elabRes.entry ?? envelope.entry,
      module_order: elabRes.order ?? [],
      modules,
      goal_origin: elabRes.goal_origin ?? null,
      root_name: elabRes.root_name ?? null,
      dcert_bytes: certBytes.length,
      kernel: kernelVer,
      certificate: [...certBytes],
      goal: [...goalBytes],
      cache,
      lean4: elabRes.lean4 ?? null,
    };
  }

  return async function handle({ tab, input, profile = 'mvp', compiler = 'stage0', execute = true, runtimeInput = [], op = 0, surface = 'wen' }) {
    switch (tab) {
      case 'project':
        return { surface, projected: projectUnifiedSurface(String(input ?? ''), surface) };
      case 'elab': {
        const elabMod = await getElab();
        const envelope = moduleEnvelope(input);
        if (envelope) return elabModuleGraph(elabMod, envelope);
        const source = typeof input === 'string' ? input : String(input?.source ?? '');
        const elabRes = json(elabMod, 1, { source, export_lean4: true });
        if (!elabRes.ok) {
          return {
            ok: false,
            verdict: elabRes.code ?? elabRes.verdict ?? 'E-ELAB-REJECTED',
            elab: elabRes,
            kernel: null,
          };
        }
        const certBytes = elabMod(2, { source });
        const isDcert = certBytes.length >= 6 && certBytes[0] === 0x44 && certBytes[1] === 0x43 && certBytes[2] === 0x45 && certBytes[3] === 0x52 && certBytes[4] === 0x54 && certBytes[5] === 0x01;
        const goalBytes = new Uint8Array(elabRes.goal_dcert ?? []);
        const kernelVer = isDcert && goalBytes.length ? verify(certBytes, goalBytes) : { ok: false, code: 'E-MISSING-DCERT' };
        const dualOk = Boolean(elabRes.ok && kernelVer.ok);
        return {
          ok: dualOk,
          verdict: dualOk ? 'PROVED_DUAL_REFEREE_OK' : (kernelVer.code ?? 'KERNEL_REJECTED'),
          referee_scope: 'independent_dcert_proof_check_against_elaborated_goal',
          elab_verdict: elabRes.verdict,
          dcert_bytes: certBytes.length,
          kernel: kernelVer,
          certificate: [...certBytes],
          goal: [...goalBytes],
          lean4: elabRes.lean4 ?? null,
          declarations: elabRes.declarations ?? [],
          projections: {
            wen: projectUnifiedSurface(source, 'wen'),
            zh: projectUnifiedSurface(source, 'zh'),
            ascii: projectUnifiedSurface(source, 'ascii'),
          },
        };
      }
      case 'smt': {
        const smtMod = await getSmt();
        const req = typeof input === 'string' ? JSON.parse(input) : input;
        const smtOp = req && (req.formula || req.expr) ? 2 : 1;
        const res = json(smtMod, smtOp, req);
        return {
          ...res,
          smt_op: smtOp,
          verdict: res.status ?? res.verdict ?? res.error?.code ?? 'UNKNOWN',
          overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
        };
      }
      case 'cgg': {
        const cggMod = await getCgg();
        const { op: cggOp, payload } = selectCggOp(input);
        const res = json(cggMod, cggOp, payload);
        const lean4 = collectCggLean4(res);
        return {
          ...res,
          ...(lean4 ? { lean4 } : {}),
          cgg_op: cggOp,
          verdict: res.status ?? res.verdict ?? res.error?.code ?? 'UNKNOWN',
          overall_certification: res.overall_certification ?? 'NEVER_CERTIFIED_BY_FINITE_LOGS',
          input_snapshot: payload,
        };
      }
      case 'surface':
        return json(core, 1, input);
      case 'referee': {
        const certificate = json(core, 6, input.model ?? input);
        if (certificate.error) return certificate;
        const result = { ...certificate, model: input.model ?? input, kernel: verify(certificate.certificate, certificate.goal) };
        if (input.audit) result.audit = json(core, 3, input.audit);
        if (input.targetB) result.targetB = json(core, 2, input.targetB);
        return result;
      }
      case 'audit':
        return json(core, 3, input);
      case 'monitor':
        return { ...json(core, 4, input), input_snapshot: input, overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS' };
      case 'stage0': {
        const stage = await selectCompiler(compiler);
        if (!['mvp', 'tail-call'].includes(profile)) throw new Error('Unknown compiler profile');
        const source = typeof input === 'string' ? input : JSON.stringify(input);
        const audit = json(stage, compiler === 'stage2' ? 2 : 3, source);
        if (audit.error) return audit;
        const bytes = stage(profile === 'tail-call' ? (compiler === 'stage2' ? 4 : 2) : 1, source);
        if (bytes[0] !== 0) return JSON.parse(decoder.decode(bytes));
        if (!WebAssembly.validate(bytes)) throw new Error('Generated WASM validation failed');
        const mod = await WebAssembly.compile(bytes);
        const imports = WebAssembly.Module.imports(mod);
        if (imports.length) throw new Error('Generated module has imports');
        const result = { compiler, profile, byteLength: bytes.length, imports: 0, valid: true, audit, wasm: bytes };
        if (execute) {
          const e = (await WebAssembly.instantiate(mod)).exports;
          const data = typeof runtimeInput === 'string' ? utf8.encode(runtimeInput) : new Uint8Array(runtimeInput);
          const ptr = e.daoli_alloc(data.length) >>> 0;
          new Uint8Array(e.memory.buffer, ptr, data.length).set(data);
          const out = BigInt.asUintN(64, e.daoli_invoke(op, ptr, data.length));
          const b = new Uint8Array(e.memory.buffer, Number(out >> 32n), Number(out & 0xffffffffn)).slice();
          result.resultBytes = [...b];
          const type = audit.functions.find((f) => f.name === audit.entry)?.result_type;
          if (b.length === 8 && type !== 'Bytes' && type !== 'Nat') {
            result.result = new DataView(b.buffer).getBigInt64(0, true).toString();
          } else {
            try { result.result = decoder.decode(b); } catch { result.result = `${b.length} binary bytes`; }
          }
        }
        return result;
      }
      case 'metadata':
        return json(await selectCompiler(compiler), compiler === 'stage2' ? 3 : 4, '');
      default:
        throw new Error('Unknown playground tab');
    }
  };
}

if (typeof self !== 'undefined' && typeof self.postMessage === 'function' && typeof document === 'undefined') {
  const ready = createHandler();
  self.onmessage = async ({ data }) => {
    try {
      const handle = await ready;
      self.postMessage({ id: data.id, ok: true, result: await handle(data) });
    } catch (error) {
      self.postMessage({ id: data.id, ok: false, error: String(error.message ?? error) });
    }
  };
}
