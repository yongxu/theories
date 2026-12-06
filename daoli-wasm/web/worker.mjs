// Shared browser/Node handler (`PRC6` M4.3 + `PRC10` Path B+ IDE v2).
// Every WASM load & ABI check delegates to `../runtime/daoli_host.mjs` (0-import, 0-float, 4-export ABI).
import {
  createDaoliHost,
  decodeBase64,
  executeWasmBytes,
  fetchModuleBytes,
  instantiateBufferModule,
} from '../runtime/daoli_host.mjs';

export { instantiateBufferModule };

const utf8 = new TextEncoder();
const decoder = new TextDecoder('utf-8', { fatal: true });

const DIST_MODULE_NAME = Object.freeze({
  core: 'daoli_core_wasm',
  daoli_core_wasm: 'daoli_core_wasm',
  kernel: 'daoli_kernel_wasm',
  daoli_kernel_wasm: 'daoli_kernel_wasm',
  stage0: 'daoli_stage0_wasm',
  daoli_stage0_wasm: 'daoli_stage0_wasm',
  stage2: 'wen-stage2',
  'wen-stage2': 'wen-stage2',
  elab: 'daoli_elab_wasm',
  daoli_elab_wasm: 'daoli_elab_wasm',
  smt: 'daoli_smt_wasm',
  daoli_smt_wasm: 'daoli_smt_wasm',
  cgg: 'daoli_cgg_wasm',
  daoli_cgg_wasm: 'daoli_cgg_wasm',
});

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

const OVERLAY_VALID_STRATA = new Set(['S1', 'S2', 'S3', 'U']);
const OVERLAY_VALID_PROVENANCES = new Set(['interactive_overlay', 'wen_definition']);
const OVERLAY_VALID_CATEGORIES = new Set([
  'CARRIER',
  'PRED',
  'PREDICATE',
  'VERB_ACTION',
  'VERB',
  'DO_INTERVENE',
  'OBSERVE',
  'PROPERTY',
  'ADJ',
  'QUOTIENT',
  'QUOTIENT_REL',
  'FW2_OFFER',
  'MODAL_DEONTIC',
  'ADVERB',
  'ADV_DEGREE',
  'ASPECT_TIME',
  'PARTICLE_COMP',
  'UNMAPPED_YET',
]);
const OVERLAY_CATEGORY_CANONICAL = Object.freeze({
  PREDICATE: 'PRED',
  VERB: 'VERB_ACTION',
  ADJ: 'PROPERTY',
  QUOTIENT_REL: 'QUOTIENT',
  MODAL_DEONTIC: 'FW2_OFFER',
});
const WEN_RHS_BY_CATEGORY = Object.freeze({
  CARRIER: '物',
  PRED: '同',
  VERB_ACTION: '行',
  DO_INTERVENE: '控',
  OBSERVE: '观',
  PROPERTY: '实',
  QUOTIENT: '概',
  FW2_OFFER: '愿',
  ADVERB: '尚',
  ADV_DEGREE: '尚',
  ASPECT_TIME: '时',
  PARTICLE_COMP: '同',
  UNMAPPED_YET: '物',
});

function assertNoFloatsDeep(value, path = 'overlay') {
  if (typeof value === 'number') {
    if (!Number.isInteger(value)) {
      throw new Error(`Float values are forbidden in ${path}`);
    }
    return;
  }
  if (Array.isArray(value)) {
    for (let i = 0; i < value.length; i++) {
      assertNoFloatsDeep(value[i], `${path}[${i}]`);
    }
    return;
  }
  if (value && typeof value === 'object') {
    for (const [k, v] of Object.entries(value)) {
      assertNoFloatsDeep(v, `${path}.${k}`);
    }
  }
}

function normalizeAnchorsList(rawAnchors) {
  if (rawAnchors === undefined || rawAnchors === null) return [];
  if (typeof rawAnchors === 'string') {
    const trimmed = rawAnchors.trim();
    return trimmed ? [trimmed] : [];
  }
  if (Array.isArray(rawAnchors)) {
    const out = [];
    for (const item of rawAnchors) {
      const s = String(item ?? '').trim();
      if (s) out.push(s);
    }
    return out;
  }
  throw new Error('OverlayEntry.lean_anchors must be a string or array of strings');
}

// Pure deterministic helper matching `daoli/semantic_compiler/interactive.py` (0 floats, 0 DOM deps):
// defaults omitted `stratum` to `"S2"` and enforces the FW2 client guard forbidding `lean_anchors` on `S3`/`U`.
export function buildInteractiveOverlayEntry({
  glyph,
  category = 'CARRIER',
  stratum = 'S2',
  offer_tag = null,
  provenance = 'interactive_overlay',
  sense_tag = null,
  triggers_projected = false,
  role_frame = null,
  lean_anchors = [],
} = {}) {
  if (typeof glyph !== 'string' || !glyph.trim()) {
    throw new Error('OverlayEntry.glyph must be a non-empty string');
  }
  const glyphClean = glyph.trim();

  const rawCat = category === undefined || category === null || category === '' ? 'CARRIER' : category;
  if (typeof rawCat !== 'string') {
    throw new Error(`Invalid category type: ${typeof rawCat}`);
  }
  const catUpper = rawCat.trim().toUpperCase();
  if (!OVERLAY_VALID_CATEGORIES.has(catUpper)) {
    throw new Error(`Invalid overlay category: ${rawCat}`);
  }
  const catClean = OVERLAY_CATEGORY_CANONICAL[catUpper] ?? catUpper;

  const rawStratum = stratum === undefined || stratum === null || stratum === '' ? 'S2' : stratum;
  if (typeof rawStratum !== 'string') {
    throw new Error(`Invalid stratum type: ${typeof rawStratum}`);
  }
  const stratumClean = rawStratum.trim();
  if (!OVERLAY_VALID_STRATA.has(stratumClean)) {
    throw new Error(`Invalid stratum ${rawStratum}; expected one of S1, S2, S3, U`);
  }

  const rawProv = provenance === undefined || provenance === null || provenance === '' ? 'interactive_overlay' : provenance;
  if (typeof rawProv !== 'string' || !OVERLAY_VALID_PROVENANCES.has(rawProv)) {
    throw new Error(`Invalid provenance ${String(rawProv)}; expected 'interactive_overlay' or 'wen_definition'`);
  }

  if (typeof triggers_projected !== 'boolean') {
    throw new Error('OverlayEntry.triggers_projected must be a boolean');
  }

  const anchors = normalizeAnchorsList(lean_anchors);
  if ((stratumClean === 'S3' || stratumClean === 'U') && anchors.length > 0) {
    throw new Error(`E-FW2-SMUGGLE: Stratum ${stratumClean} overlay entry \`${glyphClean}\` cannot declare lean_anchors`);
  }

  let offerClean = null;
  if (offer_tag !== undefined && offer_tag !== null) {
    if (typeof offer_tag !== 'string') {
      throw new Error('OverlayEntry.offer_tag must be a string or null');
    }
    offerClean = offer_tag.trim() || null;
  }

  let senseClean = null;
  if (sense_tag !== undefined && sense_tag !== null) {
    if (typeof sense_tag !== 'string') {
      throw new Error('OverlayEntry.sense_tag must be a string or null');
    }
    senseClean = sense_tag.trim() || null;
  }

  if (role_frame !== undefined && role_frame !== null) {
    assertNoFloatsDeep(role_frame, 'role_frame');
  }

  const entry = {
    glyph: glyphClean,
    category: catClean,
    stratum: stratumClean,
    triggers_projected,
    provenance: rawProv,
  };
  if (stratumClean === 'S3' || stratumClean === 'U') {
    entry.offer_tag = offerClean ?? `fw2:${glyphClean}`;
  } else if (offerClean !== null) {
    entry.offer_tag = offerClean;
  }
  if (senseClean !== null) {
    entry.sense_tag = senseClean;
  }
  if (role_frame !== undefined && role_frame !== null) {
    entry.role_frame = role_frame;
  }
  return entry;
}

// Pure deterministic helper matching `daoli/semantic_compiler/interactive.py::materialize_overlay_to_wen` & Op 15.
export function materializeOverlayToWen(entries) {
  if (!Array.isArray(entries)) {
    throw new Error('materializeOverlayToWen expects an array of overlay entries');
  }
  const lines = [];
  for (const raw of entries) {
    const entry = buildInteractiveOverlayEntry(raw);
    const tags = [entry.stratum, entry.category];
    if (entry.stratum === 'S3' || entry.stratum === 'U') {
      tags.push(`offer=${entry.offer_tag ?? `fw2:${entry.glyph}`}`);
    } else if (entry.offer_tag) {
      tags.push(`offer=${entry.offer_tag}`);
    }
    if (entry.triggers_projected) {
      tags.push('projected');
    }
    if (entry.sense_tag) {
      tags.push(`sense=${entry.sense_tag}`);
    }
    const rhs = entry.stratum === 'S3' ? '愿' : (WEN_RHS_BY_CATEGORY[entry.category] ?? '物');
    lines.push(`[${tags.join(' ')}] ${entry.glyph}者，${rhs}也。`);
  }
  return lines.join('\n');
}

function normalizeDisambiguationPin(rawPin) {
  if (rawPin === undefined || rawPin === null) return null;
  if (typeof rawPin === 'string') {
    const h = rawPin.trim();
    return h ? { ast_hash: h } : null;
  }
  if (typeof rawPin === 'object' && !Array.isArray(rawPin)) {
    const h = typeof rawPin.ast_hash === 'string' ? rawPin.ast_hash.trim() : '';
    return h ? { ast_hash: h } : null;
  }
  throw new Error('disambiguation_pin must be { ast_hash } or a non-empty hash string');
}

function normalizeSessionLexiconOverlay(rawOverlay) {
  if (rawOverlay === undefined || rawOverlay === null) return null;
  if (Array.isArray(rawOverlay)) {
    if (!rawOverlay.length) return null;
    return { custom_entries: rawOverlay.map((item) => buildInteractiveOverlayEntry(item)) };
  }
  if (typeof rawOverlay !== 'object') {
    throw new Error('lexicon_overlay must be an object { custom_entries: [...] }');
  }
  assertNoFloatsDeep(rawOverlay, 'lexicon_overlay');
  const hasOtherKeys = Object.keys(rawOverlay).some((k) => k !== 'custom_entries' && rawOverlay[k] !== undefined && rawOverlay[k] !== null);
  const hasEntries = Array.isArray(rawOverlay.custom_entries) && rawOverlay.custom_entries.length > 0;
  if (!hasOtherKeys && !hasEntries) return null;
  return { ...rawOverlay };
}

function attachOp15SessionOptions(selected, opts = {}) {
  if (selected.op !== 15) return selected;
  const payload = { ...selected.payload };
  if (payload.lexicon_overlay === undefined && opts?.lexicon_overlay !== undefined && opts?.lexicon_overlay !== null) {
    const ov = normalizeSessionLexiconOverlay(opts.lexicon_overlay);
    if (ov) payload.lexicon_overlay = ov;
  } else if (payload.lexicon_overlay !== undefined && payload.lexicon_overlay !== null) {
    assertNoFloatsDeep(payload.lexicon_overlay, 'lexicon_overlay');
  }
  if (payload.disambiguation_pin === undefined && opts?.disambiguation_pin !== undefined && opts?.disambiguation_pin !== null) {
    const pin = normalizeDisambiguationPin(opts.disambiguation_pin);
    if (pin) payload.disambiguation_pin = pin;
  } else if (payload.disambiguation_pin !== undefined && payload.disambiguation_pin !== null) {
    const pin = normalizeDisambiguationPin(payload.disambiguation_pin);
    if (pin) payload.disambiguation_pin = pin;
    else delete payload.disambiguation_pin;
  }
  return { op: 15, payload };
}

// `daoli-cgg` request: `{ op, payload }`, raw Chinese prose (Op 15), or a flat payload whose
// shape selects Op 12 / 13 / 14 / 15.
export function selectCggOp(input, opts = {}) {
  if (typeof input === 'string' && !input.trimStart().startsWith('{')) {
    const text = input.trim();
    if (!text) throw new Error('CGG input cannot be empty');
    return attachOp15SessionOptions({
      op: 15,
      payload: {
        schema_version: 'cgg-wall3-v1',
        mode: 'fiber_chart',
        text,
      },
    }, opts);
  }
  const req = typeof input === 'string' ? JSON.parse(input) : input;
  if (!req || typeof req !== 'object' || Array.isArray(req)) throw new Error('CGG request must be a JSON object or Chinese prose');
  if (Number.isInteger(req.op)) {
    const payload = 'payload' in req ? req.payload : Object.fromEntries(Object.entries(req).filter(([k]) => !CGG_ENVELOPE_KEYS.has(k)));
    return attachOp15SessionOptions({ op: req.op, payload }, opts);
  }
  const payload = Object.fromEntries(Object.entries(req).filter(([k]) => !CGG_ENVELOPE_KEYS.has(k)));
  if (
    req.mode === 'fiber_chart' ||
    (typeof req.text === 'string' && !('ast' in req) && !('node' in req) && !('wire' in req) && !('bundle' in req) && !('loci' in req) && !('effects' in req))
  ) {
    return attachOp15SessionOptions({
      op: 15,
      payload: {
        schema_version: 'cgg-wall3-v1',
        mode: 'fiber_chart',
        ...payload,
      },
    }, opts);
  }
  if (
    req.kind === 'cgg-unfolding-cert-v1' ||
    req.mode === 'unfolding_cert' ||
    req.mode === 'verb_transition' ||
    'bundle' in req ||
    'unfolding_step' in req ||
    'trajectory' in req ||
    'theorem_targets' in req ||
    'support_flows' in req ||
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
  throw new Error('Cannot select a CGG op: give Chinese prose (Op 15), { op, payload }, a cgg-wall3-v1 wire (ast), a VerbSchema spec (verb + effects), or an Op 14 unfolding trajectory (unfolding_step / trajectory)');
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

const isDcertBytes = (b) => b.length >= 6 && b[0] === 0x44 && b[1] === 0x43 && b[2] === 0x45 && b[3] === 0x52 && b[4] === 0x54 && b[5] === 0x01;

function parseBinaryInput(value, label = 'bytes') {
  if (value === undefined || value === null || value === '') return new Uint8Array(0);
  if (value instanceof Uint8Array) return value;
  if (ArrayBuffer.isView(value)) return new Uint8Array(value.buffer, value.byteOffset, value.byteLength);
  if (Array.isArray(value)) return Uint8Array.from(value);
  if (typeof value !== 'string') throw new Error(`${label} must be hex, base64, Uint8Array, or byte array`);
  const trimmed = value.trim();
  if (!trimmed) return new Uint8Array(0);
  const compact = trimmed.replace(/\s+/g, '');
  const hexCandidate = compact.startsWith('0x') || compact.startsWith('0X') ? compact.slice(2) : compact;
  if (hexCandidate.length >= 2 && hexCandidate.length % 2 === 0 && /^[0-9a-fA-F]+$/.test(hexCandidate)) {
    const out = new Uint8Array(hexCandidate.length / 2);
    for (let i = 0; i < out.length; i++) out[i] = Number.parseInt(hexCandidate.slice(i * 2, i * 2 + 2), 16);
    return out;
  }
  return decodeBase64(compact);
}

function clampU32Budget(rawVal, ceiling) {
  if (rawVal === undefined || rawVal === null || rawVal === '') return 0;
  const n = Number(rawVal);
  if (!Number.isFinite(n) || n < 0) return 0;
  const intVal = Math.trunc(n);
  if (intVal === 0) return 0;
  const maxAllowed = Math.min(0xffffffff, Number.isFinite(Number(ceiling)) ? Number(ceiling) : 0xffffffff);
  return Math.min(intVal, maxAllowed) >>> 0;
}

function writeBudgetHeader5(dv, offset, budgets = {}, ceilings = {}) {
  const words = [
    clampU32Budget(budgets.max_steps, ceilings.max_steps),
    clampU32Budget(budgets.max_level_branches, ceilings.max_level_branches),
    clampU32Budget(budgets.max_traversals, ceilings.max_traversals),
    clampU32Budget(budgets.max_depth, ceilings.max_depth),
    clampU32Budget(budgets.max_alloc_bytes, ceilings.max_alloc_bytes),
  ];
  for (let i = 0; i < 5; i++) dv.setUint32(offset + i * 4, words[i], true);
  return {
    max_steps: words[0],
    max_level_branches: words[1],
    max_traversals: words[2],
    max_depth: words[3],
    max_alloc_bytes: words[4],
  };
}

function hasJsonFloatLiteral(rawText) {
  if (typeof rawText !== 'string') return false;
  // Strip JSON strings, then detect any decimal or exponent literal.
  const withoutStrings = rawText.replace(/"(?:\\.|[^"\\])*"/g, '""');
  return /-?\d+(?:\.\d+[eE][+-]?\d+|\.\d+|[eE][+-]?\d+)/.test(withoutStrings);
}

function normalizeLociList(rawLoci, rawCouplings) {
  const out = [];
  const seen = new Set();
  const pushLocus = (id, item) => {
    const lid = String(id ?? item?.id ?? item?.locus_id ?? '');
    if (!lid || seen.has(lid)) return;
    seen.add(lid);
    out.push(typeof item === 'object' && item ? { id: lid, ...item } : { id: lid });
  };
  if (Array.isArray(rawLoci)) {
    for (const entry of rawLoci) {
      if (typeof entry === 'string') pushLocus(entry, null);
      else if (Array.isArray(entry) && entry.length >= 2) pushLocus(entry[0], entry[1]);
      else if (entry && typeof entry === 'object') pushLocus(entry.id ?? entry.locus_id, entry);
    }
  } else if (rawLoci && typeof rawLoci === 'object') {
    for (const [k, val] of Object.entries(rawLoci)) pushLocus(k, val);
  }
  if (Array.isArray(rawCouplings)) {
    for (const c of rawCouplings) {
      const obs = c?.observer ?? c?.observer_locus;
      const tgt = c?.observed ?? c?.observed_locus;
      if (obs && !seen.has(obs)) pushLocus(obs, null);
      if (tgt && !seen.has(tgt)) pushLocus(tgt, null);
    }
  }
  return out;
}

function normalizeCouplingsList(rawCouplings) {
  if (!Array.isArray(rawCouplings)) return [];
  return rawCouplings.map((c) => {
    const observer = c?.observer ?? c?.observer_locus ?? '';
    const observed = c?.observed ?? c?.observed_locus ?? '';
    const fiberMap = Array.isArray(c?.fiber_map)
      ? c.fiber_map
      : (c?.fiber_map && typeof c.fiber_map === 'object' ? Object.entries(c.fiber_map) : []);
    const disturbance = Array.isArray(c?.disturbance)
      ? c.disturbance
      : (c?.disturbance && typeof c.disturbance === 'object' ? Object.entries(c.disturbance) : []);
    return { ...c, observer, observed, fiber_map: fiberMap, disturbance };
  });
}

// Curated core Rosetta entries augmenting `hover_docs.json` + `kernel_packages.json` so
// `道/理/界/盲/抓/当/常/如`, `当`/`常` 3-way splits, Rule 2 `依然未知`, and 3-grade verification
// status are always inspectable offline.
const ROSETTA_CORE_AUGMENTS = [
  {
    id: 'core_glyph:道',
    glyph: '道',
    surfaces: { wen: '道', zh: '大化流行之关系展开', ascii: 'Dao.Unfolding' },
    kind: 'rosetta_core_glyph',
    stratum: 'S1',
    const_ids: [147],
    band: 1,
    operator_kind: 'CARRIER / OPENING_PASSTHROUGH',
    wall3_combinator: 'K5.Reach',
    wall3_group: 'K_5',
    forbid_lean_anchors: false,
    unmapped_yet: false,
    verification_grade: 'Dual-Checked',
    doc: 'One interconnected causal unfolding (`道`) and finite articulation (`道可道，非常道`, `验 ⊭`).',
    lean_snippet: '序;\n律 dao_open (P : 命) (h : P) : P := 证 { 确 h };',
    cgg_example: 'Op 14 · 见道 Open Future AG EF + Lean 4 (FINITE_MODEL_PROPERTY_PROVED)',
  },
  {
    id: 'core_glyph:盲',
    glyph: '盲',
    surfaces: { wen: '盲', zh: '界盲 / 致盲遮蔽', ascii: 'QuotBlind' },
    kind: 'rosetta_core_glyph',
    stratum: 'S1',
    const_ids: [141, 134],
    band: 1,
    operator_kind: 'QUOTIENT / DO_INTERVENE',
    wall3_combinator: 'K4.ExactSummary',
    wall3_group: 'K_4',
    forbid_lean_anchors: false,
    unmapped_yet: false,
    verification_grade: 'Dual-Checked',
    doc: 'Guard 1 relational projection blindness (`界盲`: `Agree s1 s2 ∧ P s1 ∧ ¬ P s2`); triggered by coarsening operators (`只看`, `仅指`), never statically by carrier nouns (`分数`, `指标`, `系统`).',
    lean_snippet: '序;\n-- Guard 1 witness: Agree s1 s2 ∧ P s1 ∧ ¬ P s2 (Becoming.Kernel.Modal.agree_refutes_closed_cert)\n律 blind_witness_note : DTrue := DTrue.intro;',
    cgg_example: '系统只看分数，时间长了就会越来越盲',
  },
  {
    id: 'core_glyph:抓',
    glyph: '抓',
    surfaces: { wen: '抓', zh: '持握限制 (中性)', ascii: 'grasp (neutral)' },
    kind: 'rosetta_core_glyph',
    stratum: 'S1',
    const_ids: [131, 134],
    band: 1,
    operator_kind: 'VERB_ACTION / DO_INTERVENE',
    wall3_combinator: 'K1.App / K2.Restrict',
    wall3_group: 'K_1 / K_2',
    forbid_lean_anchors: false,
    unmapped_yet: false,
    verification_grade: 'Dual-Checked',
    doc: 'Law 1 neutral VerbSchema (`抓栏杆不坠` vs `抓雏鸟伤其羽`): identical neutral `AddEdge("held_by")` + `RestrictTransitions("free_move")`; stability vs. harm emerges solely from `UnfoldingState`.',
    lean_snippet: '序;\n-- Neutral VerbSchema 抓 (no built-in praise/blame): K1.App + K2.Restrict\n律 grasp_neutral : ∀ (P : 命), P → P := 证 { 引 hp; 确 hp };',
    cgg_example: 'Op 13 · VerbSchema 抓 neutral S1 (SHAPE_AND_TAINT_CHECKED)',
  },
  {
    id: 'core_glyph:当',
    glyph: '当',
    surfaces: { wen: '当 (即 / 今 / 应)', zh: '当三析 (即·今·应)', ascii: 'dang (iff / now / ought)' },
    kind: 'fw2_three_way_split',
    stratum: 'S3',
    const_ids: [131, 140, 149],
    band: 1,
    operator_kind: 'FW2_DUAL_GUARD',
    wall3_combinator: 'K1.App | K4.ContextEq | K6b.OfferFW2',
    wall3_group: 'K_1 / K_4 / K_6b',
    forbid_lean_anchors: true,
    unmapped_yet: false,
    verification_grade: 'Std-3 Cited',
    splits: [
      { tag: '当@即', stratum: 'S1', combinator: 'K1.App (131)', gloss: '当且仅当 (iff, ↔)' },
      { tag: '当@今', stratum: 'S1', combinator: 'K4.ContextEq (140)', gloss: '当际 (t = now)' },
      { tag: '当@应', stratum: 'S3', combinator: 'K6b.OfferFW2 (149)', gloss: '当为/应当 (FW2 deontic O, lean_anchors forbidden)' },
    ],
    doc: 'Bare `当` is blocked by Firewall 2 (`E-FW2-DUAL-BARE`), except safe compounds (`应当` in S3). Disambiguate into the 3-way split `当@即` (`S1` iff), `当@今` (`S1` now), or `当@应` (`S3` normative).',
    lean_snippet: '序;\n愿 shengsheng (id := 1) : "当@应 stays S3 without lean_anchors";\n律 dang_iff (P : 命) : P → P := 证 { 引 h; 确 h };',
    cgg_example: 'Op 12 · FW2 S1→S3 smuggle (REJECTED_FW2)',
  },
  {
    id: 'core_glyph:常',
    glyph: '常',
    surfaces: { wen: '常 (恒 / 频 / 纲)', zh: '常三析 (恒·频·纲)', ascii: 'chang (invariant / freq / precept)' },
    kind: 'fw2_three_way_split',
    stratum: 'S1',
    const_ids: [145, 148, 149],
    band: 1,
    operator_kind: 'FIXPOINT / MONITOR / OFFER',
    wall3_combinator: 'K5.Gfp | K6a.MonitorFW1 | K6b.OfferFW2',
    wall3_group: 'K_5 / K_6a / K_6b',
    forbid_lean_anchors: false,
    unmapped_yet: false,
    verification_grade: 'Lean-0ax',
    splits: [
      { tag: '常@恒', stratum: 'S1', combinator: 'K5.Gfp (145)', gloss: '恒常/跨全步不变 (eternal model invariant, time_atom: dao)' },
      { tag: '常@频', stratum: 'S2', combinator: 'K6a.MonitorFW1 (148)', gloss: '有限窗频次经验规律 (S2 empirical frequency, time_atom: ji)' },
      { tag: '常@纲', stratum: 'S3', combinator: 'K6b.OfferFW2 (149)', gloss: '伦理常纲 (FW2 S3 normative precept, time_atom: wei)' },
    ],
    doc: '3-way split separating model invariance (`常@恒`, `S1`, `K5.Gfp`), finite empirical frequency (`常@频`, `S2`, `K6a.MonitorFW1`, `验 ⊭`), and normative precept (`常@纲`, `S3`, `K6b.OfferFW2`, `独 ⊭`).',
    lean_snippet: '序;\n律 chang_heng (P : 命) : P → P := 证 { 引 h; 确 h };',
    cgg_example: 'Op 14 · 见道 Open Future AG EF + Lean 4 (FINITE_MODEL_PROPERTY_PROVED)',
  },
  {
    id: 'core_glyph:如',
    glyph: '如',
    surfaces: { wen: '如 (假如 / 如果 / 如何)', zh: '依然未知 (Rule 2)', ascii: 'unmapped_yet (ru)' },
    kind: 'unmapped_yet',
    stratum: 'S1',
    const_ids: [128],
    band: 1,
    operator_kind: 'UNMAPPED_YET (OPEN_LOCUS)',
    wall3_combinator: 'Core.Root',
    wall3_group: 'leaf',
    forbid_lean_anchors: false,
    unmapped_yet: true,
    rule2_note: 'Rule 2 (5 Dec 2026): zero corpus hits means 依然未知 (still unknown), NEVER deadwood (死字) or safe to erase. Kept open as OPEN_LOCUS (UNDECIDED_UNMAPPED_YET, kernel_verified = false).',
    verification_grade: 'Std-3 Cited',
    doc: 'Rule 2 open unknown (`如`, `假如`, `如果`, `如何`): forces `has_open_locus = true` (`UNDECIDED_UNMAPPED_YET`), never erased as deadwood and never falsely certified.',
    lean_snippet: '// Rule 2: `如` is OPEN_LOCUS (`依然未知`); finite checks remain UNDECIDED_UNMAPPED_YET.',
    cgg_example: '如是观之',
  },
];

function bandForIds(ids) {
  if (!ids || !ids.length) return null;
  const id = Number(ids[0]);
  if (id >= 1 && id <= 127) return 0;
  if (id >= 128 && id <= 191) return 1;
  if (id >= 192) return 2;
  return null;
}

function bandLabel(band) {
  if (band === 0) return 'Band 0 (1..127)';
  if (band === 1) return 'Band 1 (128..191)';
  if (band === 2) return 'Band 2 (192+)';
  return 'Surface / Unbound';
}

function buildRosettaIndex(hoverDocs, kernelPkgs, census) {
  const entries = [];
  const seenKeys = new Set();
  const censusStatusByKey = new Map();
  if (census && typeof census === 'object') {
    const items = Array.isArray(census.entries) ? census.entries : (Array.isArray(census.records) ? census.records : []);
    for (const c of items) {
      const k = c?.glyph ?? c?.key ?? c?.name ?? c?.id;
      if (k) censusStatusByKey.set(String(k), c);
    }
  }

  const gradeFrom = (stratum, forbidAnchors, constIds, key) => {
    const c = censusStatusByKey.get(String(key));
    if (c?.verification_grade) return c.verification_grade;
    if (c?.dual_checked) return 'Dual-Checked';
    if (c?.lean_0ax) return 'Lean-0ax';
    if (forbidAnchors || stratum === 'S3' || stratum === 'U') return 'Std-3 Cited';
    if (Array.isArray(constIds) && constIds.length > 0) return 'Dual-Checked';
    if (stratum === 'S1' || stratum === 'S2') return 'Lean-0ax';
    return 'Std-3 Cited';
  };

  for (const aug of ROSETTA_CORE_AUGMENTS) {
    seenKeys.add(aug.glyph);
    entries.push({ ...aug, band_label: bandLabel(aug.band) });
  }

  for (const e of hoverDocs?.entries ?? []) {
    const glyph = e.surfaces?.wen ?? e.zh_label ?? e.key.split(':').slice(1).join(':');
    const constIds = e.unified_const_id !== undefined
      ? [e.unified_const_id]
      : (Array.isArray(e.const_ids_unified_band1) ? e.const_ids_unified_band1 : []);
    const band = e.band === 'band_1' ? 1 : e.band === 'band_0' ? 0 : e.band === 'band_2' ? 2 : bandForIds(constIds);
    const stratum = e.stratum ?? (e.kind === 'unfolding_mode' ? 'S1' : 'S1');
    const forbid = Boolean(e.forbid_lean_anchors);
    const wenSurf = e.surfaces?.wen ?? glyph;
    const zhSurf = e.surfaces?.zh ?? e.zh_label ?? wenSurf;
    const asciiSurf = e.surfaces?.ascii ?? e.concept_id ?? e.key;
    const combinator = Array.isArray(e.combinator_symbols)
      ? e.combinator_symbols.join(' / ')
      : (e.kind === 'cgg_combinator' ? e.key.replace(/^combinator:/, '') : (e.fiber ?? e.kind));

    const item = {
      id: e.key,
      glyph,
      surfaces: { wen: wenSurf, zh: zhSurf, ascii: asciiSurf },
      kind: e.kind,
      stratum,
      const_ids: constIds,
      legacy_const_ids: e.legacy_const_id !== undefined ? [e.legacy_const_id] : (e.const_ids_legacy ?? []),
      band,
      band_label: bandLabel(band),
      operator_kind: e.fiber ?? e.kind,
      wall3_combinator: combinator,
      wall3_group: e.group ?? null,
      exemplars: e.exemplars ?? [],
      forbid_lean_anchors: forbid,
      unmapped_yet: false,
      verification_grade: gradeFrom(stratum, forbid, constIds, glyph),
      doc: e.doc ?? '',
      lean_snippet: stratum === 'S3'
        ? `序;\n愿 offer_${asciiSurf.replace(/[^A-Za-z0-9_]/g, '_')} (id := 1) : "${wenSurf}";`
        : stratum === 'U'
          ? `序;\n读 obs_u (id := 9) : "${wenSurf} (isolated U)";`
          : `序;\n// ${wenSurf} · ${zhSurf} · ${asciiSurf}\n律 ex_${asciiSurf.replace(/[^A-Za-z0-9_]/g, '_')} (P : 命) (h : P) : P := 证 { 确 h };`,
      cgg_example: e.kind === 'unfolding_mode' && Array.isArray(e.exemplars) && e.exemplars.length
        ? `${e.exemplars[0]}栏杆不坠`
        : 'Op 12 · S1 若开，则流 (SHAPE_AND_TAINT_CHECKED)',
    };
    if (e.key === 'RegisterTag:理') {
      item.doc = `${item.doc} Register 1 (理 ⊢) models invariant dynamics cleanly; never entails S3 offers (独 ⊭).`;
    }
    if (e.key === 'ext:界') {
      item.doc = `${item.doc} Paired with Guard 1 界盲 (` + '`Agree s1 s2 ∧ P s1 ∧ ¬ P s2`' + `).`;
    }
    if (e.key === 'unfolding:feedback_fixpoint') {
      item.splits = ROSETTA_CORE_AUGMENTS.find((x) => x.glyph === '常')?.splits ?? null;
    }
    entries.push(item);
  }

  for (const row of kernelPkgs?.daoli_elab_prelude ?? []) {
    entries.push({
      id: `elab_prelude:${row.unified_id}`,
      glyph: row.short_name ?? row.name,
      surfaces: { wen: row.name, zh: row.name, ascii: row.short_name ?? row.name },
      kind: `prelude_${row.kind}`,
      stratum: row.stratum ?? 'S1',
      const_ids: [row.unified_id],
      legacy_const_ids: [row.legacy_id],
      band: 0,
      band_label: bandLabel(0),
      operator_kind: row.kind,
      wall3_combinator: 'Core.Prelude',
      wall3_group: 'band_0',
      forbid_lean_anchors: Boolean(row.forbid_lean_anchors),
      unmapped_yet: false,
      verification_grade: 'Dual-Checked',
      doc: `daoli-elab prelude ${row.kind} (ConstId ${row.unified_id})`,
      lean_snippet: `序;\n// Uses prelude ${row.name} (ConstId ${row.unified_id})\n律 prelude_ref : DTrue := DTrue.intro;`,
      cgg_example: 'Op 12 · S1 若开，则流 (SHAPE_AND_TAINT_CHECKED)',
    });
  }

  for (const row of kernelPkgs?.daoli_cgg_prelude ?? []) {
    entries.push({
      id: `cgg_prelude:${row.unified_id}`,
      glyph: row.name,
      surfaces: { wen: row.name, zh: row.const_name, ascii: row.name },
      kind: `cgg_prelude_${row.kind}`,
      stratum: row.stratum ?? 'S1',
      const_ids: [row.unified_id],
      legacy_const_ids: [row.legacy_cgg_id],
      band: 0,
      band_label: bandLabel(0),
      operator_kind: row.const_name,
      wall3_combinator: row.name,
      wall3_group: 'band_0',
      forbid_lean_anchors: Boolean(row.forbid_lean_anchors),
      unmapped_yet: false,
      verification_grade: 'Dual-Checked',
      doc: `daoli-cgg auxiliary prelude ${row.name} (legacy ${row.legacy_cgg_id} -> unified Band 0 ConstId ${row.unified_id})`,
      lean_snippet: `序;\n// CGG prelude ${row.name} (ConstId ${row.unified_id})\n律 cgg_ref : DTrue := DTrue.intro;`,
      cgg_example: 'Op 14 · 见道 Open Future AG EF + Lean 4 (FINITE_MODEL_PROPERTY_PROVED)',
    });
  }

  return {
    schema_version: hoverDocs?.schema_version ?? kernelPkgs?.schema_version ?? 'daoli-spec-v1',
    spec_stamps: hoverDocs?.spec_stamps ?? {},
    const_id_bands: kernelPkgs?.const_id_bands ?? hoverDocs?.const_id_bands ?? {},
    has_census: Boolean(census),
    total_count: entries.length,
    entries,
  };
}

function filterRosettaEntries(index, filter = {}) {
  const q = String(filter.query ?? '').trim().toLowerCase();
  const band = filter.band === undefined || filter.band === null || filter.band === 'all' ? 'all' : String(filter.band);
  const stratum = filter.stratum === undefined || filter.stratum === null || filter.stratum === 'all' ? 'all' : String(filter.stratum);
  return index.entries.filter((e) => {
    if (band !== 'all' && String(e.band) !== band) return false;
    if (stratum !== 'all' && e.stratum !== stratum) return false;
    if (!q) return true;
    const hay = [
      e.id,
      e.glyph,
      e.surfaces?.wen,
      e.surfaces?.zh,
      e.surfaces?.ascii,
      e.kind,
      e.stratum,
      e.operator_kind,
      e.wall3_combinator,
      e.doc,
      e.rule2_note,
      ...(e.const_ids ?? []).map(String),
      ...(e.exemplars ?? []),
      ...(e.splits ?? []).flatMap((s) => [s.tag, s.stratum, s.combinator, s.gloss]),
    ]
      .filter(Boolean)
      .join(' ')
      .toLowerCase();
    return hay.includes(q);
  });
}

export async function createHandler(readBytes = null, options = {}) {
  const loadModule = readBytes
    ? async ({ module }) => {
        const distName = DIST_MODULE_NAME[module] ?? module;
        const bytes = await readBytes(distName);
        return {
          bytes,
          cacheKey: `custom:${distName}`,
          strictExports: distName !== 'wen-stage2',
        };
      }
    : fetchModuleBytes;

  const host = createDaoliHost({ loadModule });
  const getModuleInvoker = async (name) => {
    const entry = await host.getInvoker({ module: name });
    return (op, input) => entry.invoke(op, input);
  };

  // Pre-load core, kernel, and stage0 at startup for backwards compatibility with v1.
  const [core, kernel, stage0] = await Promise.all(['core', 'kernel', 'stage0'].map(getModuleInvoker));
  let stage2;
  let elab;
  let smt;
  let cgg;
  let rosettaCache;

  async function selectCompiler(compiler) {
    if (compiler === 'stage0') return stage0;
    if (compiler === 'stage2') return (stage2 ??= await getModuleInvoker('stage2'));
    throw new Error('Unknown compiler: ' + compiler);
  }
  async function getElab() { return (elab ??= await getModuleInvoker('elab')); }
  async function getSmt() { return (smt ??= await getModuleInvoker('smt')); }
  async function getCgg() { return (cgg ??= await getModuleInvoker('cgg')); }

  const json = (f, op, v) => JSON.parse(decoder.decode(f(op, v)));

  async function readDistJson(filename, optional = false) {
    if (typeof options.readJson === 'function') {
      return options.readJson(filename, optional);
    }
    if (typeof process !== 'undefined' && process.versions?.node && typeof fetch !== 'function' || (typeof process !== 'undefined' && process.versions?.node && !globalThis.window)) {
      const { readFile } = await import('node:fs/promises');
      try {
        return JSON.parse(await readFile(new URL(`./dist/${filename}`, import.meta.url), 'utf8'));
      } catch (err) {
        if (optional && err.code === 'ENOENT') return null;
        throw err;
      }
    }
    const resp = await fetch(new URL(`./dist/${filename}`, import.meta.url));
    if (!resp.ok) {
      if (optional && resp.status === 404) return null;
      throw new Error(`Missing dist/${filename} (HTTP ${resp.status}). Run web/copy_wasm.mjs first.`);
    }
    return resp.json();
  }

  async function getRosettaIndex() {
    if (rosettaCache) return rosettaCache;
    const [hoverDocs, kernelPkgs, census] = await Promise.all([
      readDistJson('hover_docs.json', false),
      readDistJson('kernel_packages.json', false),
      readDistJson('lean-dcert-census.json', true),
    ]);
    rosettaCache = buildRosettaIndex(hoverDocs, kernelPkgs, census);
    return rosettaCache;
  }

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

  function getKernelInfo() {
    return json(kernel, 4, new Uint8Array(0));
  }

  function runDcertOp5(dcertBytes, goalBytes, budgets = {}) {
    const info = getKernelInfo();
    const ceilings = info.ceilings ?? {};
    const frame = new Uint8Array(28 + dcertBytes.length + goalBytes.length);
    const dv = new DataView(frame.buffer);
    const applied = writeBudgetHeader5(dv, 0, budgets, ceilings);
    dv.setUint32(20, dcertBytes.length, true);
    frame.set(dcertBytes, 24);
    dv.setUint32(24 + dcertBytes.length, goalBytes.length, true);
    frame.set(goalBytes, 28 + dcertBytes.length);
    const verifyRes = json(kernel, 5, frame);
    return { info, applied, verifyRes };
  }

  function runDcertOp6(dcertBytes, budgets = {}) {
    const info = getKernelInfo();
    const ceilings = info.ceilings ?? {};
    const frame = new Uint8Array(24 + dcertBytes.length);
    const dv = new DataView(frame.buffer);
    const applied = writeBudgetHeader5(dv, 0, budgets, ceilings);
    dv.setUint32(20, dcertBytes.length, true);
    frame.set(dcertBytes, 24);
    const exportRes = json(kernel, 6, frame);
    return { info, applied, exportRes };
  }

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

  return async function handle({
    tab,
    input,
    profile = 'mvp',
    compiler = 'stage0',
    execute = true,
    runtimeInput = [],
    op = 0,
    surface = 'wen',
    lexicon_overlay = null,
    disambiguation_pin = null,
  }) {
    switch (tab) {
      case 'project':
        return { surface, projected: projectUnifiedSurface(String(input ?? ''), surface) };
      case 'kernel_info':
        return getKernelInfo();
      case 'dcert_sample': {
        const elabMod = await getElab();
        const sampleSource = '序;\n律 sample_id_bool (b : DBool) : DEq DBool b b := 证 { 自反 };';
        const elabRes = json(elabMod, 1, { source: sampleSource, export_lean4: false });
        const certBytes = elabMod(2, { source: sampleSource });
        const goalBytes = new Uint8Array(elabRes.goal_dcert ?? []);
        return {
          ok: Boolean(elabRes.ok && isDcertBytes(certBytes) && goalBytes.length),
          source: sampleSource,
          certificate: [...certBytes],
          goal: [...goalBytes],
        };
      }
      case 'dcert': {
        const req = typeof input === 'string' ? JSON.parse(input) : input;
        if (!req || typeof req !== 'object') throw new Error('DCERT request must be an object with dcert and goal');
        const dcertBytes = parseBinaryInput(req.dcert ?? req.certificate ?? req.dcert_hex ?? req.dcert_b64, 'dcert');
        const goalBytes = parseBinaryInput(req.goal ?? req.goal_dcert ?? req.goal_hex ?? req.goal_b64, 'goal');
        const budgets = req.budgets ?? {};
        const { info, applied, verifyRes } = runDcertOp5(dcertBytes, goalBytes, budgets);
        let exportRes = null;
        if (req.export_lean4) {
          exportRes = runDcertOp6(dcertBytes, budgets).exportRes;
        }
        return {
          ok: Boolean(verifyRes.ok),
          mode: 'dcert',
          verdict: verifyRes.ok ? 'ACCEPTED' : (verifyRes.code ?? 'REJECTED'),
          kernel: verifyRes,
          dcert_bytes: dcertBytes.length,
          goal_bytes: goalBytes.length,
          budgets_applied: applied,
          kernel_ceilings: info.ceilings ?? null,
          kernel_defaults: info.defaults ?? null,
          fw2_clean_s1: Boolean(verifyRes.ok && verifyRes.stratum === 'S1'),
          certificate: [...dcertBytes],
          goal: [...goalBytes],
          lean4: exportRes?.ok ? exportRes.lean4 : null,
          lean4_export: exportRes,
          overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
        };
      }
      case 'dcert_export': {
        const req = typeof input === 'string' ? JSON.parse(input) : input;
        const dcertBytes = parseBinaryInput(req?.dcert ?? req?.certificate ?? req?.dcert_hex ?? req?.dcert_b64, 'dcert');
        const budgets = req?.budgets ?? {};
        const { info, applied, exportRes } = runDcertOp6(dcertBytes, budgets);
        return {
          ok: Boolean(exportRes.ok),
          mode: 'dcert_export',
          verdict: exportRes.ok ? 'LEAN4_EXPORTED' : (exportRes.code ?? 'REJECTED'),
          kernel: exportRes,
          dcert_bytes: dcertBytes.length,
          budgets_applied: applied,
          kernel_ceilings: info.ceilings ?? null,
          fw2_clean_s1: Boolean(exportRes.ok && (exportRes.stratum ?? 'S1') === 'S1'),
          lean4: exportRes.ok ? exportRes.lean4 : null,
          overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
        };
      }
      case 'guard': {
        const rawText = typeof input === 'string' ? input : null;
        if (rawText && hasJsonFloatLiteral(rawText)) {
          return {
            ok: false,
            mode: 'guard',
            verdict: 'COMPILE_ERROR:FLOAT_FORBIDDEN',
            stratum: 'S2',
            overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
            error: { code: 'COMPILE_ERROR:FLOAT_FORBIDDEN', message: 'Floating-point numbers are forbidden in daoli-obs-v1 envelopes; use integers or exact "p/q" strings.' },
          };
        }
        const env = rawText ? JSON.parse(rawText) : input;
        if (!env || typeof env !== 'object' || Array.isArray(env)) {
          throw new Error('Alignment Guard envelope must be a JSON object');
        }
        const schemaVersion = env.schema_version ?? env.schema ?? env.kind ?? 'daoli-obs-v1';
        const stratum = env.stratum ?? env.unfolding_state?.stratum ?? env.state?.stratum ?? 'S2';
        const rawState = env.unfolding_state ?? env.state ?? env.bundle ?? env;
        const couplings = normalizeCouplingsList(rawState?.couplings ?? env.couplings);
        const loci = normalizeLociList(rawState?.loci ?? env.loci, couplings);
        const unfoldingStep = rawState?.unfolding_step ?? env.unfolding_step ?? null;
        const graphTraj = (rawState?.trajectory && !Array.isArray(rawState.trajectory)) ? rawState.trajectory : ((env.trajectory && !Array.isArray(env.trajectory)) ? env.trajectory : null);
        const unfoldingState = { loci, couplings, ...(unfoldingStep ? { unfolding_step: unfoldingStep } : {}), ...(graphTraj ? { trajectory: graphTraj } : {}) };

        const rawVerdict = String(env.verdict ?? env.status ?? env.judgment_verdict ?? env.outcome ?? 'UNDECIDED_BOUNDED');
        const unmappedGlyphs = Array.isArray(env.unmapped_glyphs) ? env.unmapped_glyphs : (Array.isArray(env.unmapped_slots) ? env.unmapped_slots : []);
        const fw1Violation = env.certify_eternal === true || /^(CERTIFIED|ETERNAL|PROVED_ETERNAL)/i.test(rawVerdict);
        const fw2Violation = (stratum === 'S3' && Array.isArray(env.lean_anchors) && env.lean_anchors.length > 0) || (stratum === 'U' && Boolean(env.imported_into_logic));

        const wasmMode = env.wasm_check ?? 'auto';
        let wasmCheck = null;
        const coreAuditPayload = env.audit ?? env.target_b ?? ((Array.isArray(env.premises) && Array.isArray(env.states)) ? env : null);
        const coreMonitorPayload = env.monitor ?? ((env.observation_map || env.obs || env.mode === 'ville' || env.mode === 'run' || (Array.isArray(env.premises) && Array.isArray(env.trajectory))) ? env : null);
        const cggOp14Bundle = env.bundle ?? (env.cgg_op14 ?? ((loci.length && (unfoldingStep || env.theorem_targets || graphTraj)) ? {
          schema_version: 'cgg-wall3-v1',
          stratum: ['S1', 'S2', 'S3', 'U'].includes(stratum) ? stratum : 'S1',
          lean_anchors: Array.isArray(env.lean_anchors) ? env.lean_anchors : [],
          unmapped_slots: unmappedGlyphs,
          claim_non_disturbance: Boolean(env.claim_non_disturbance),
          theorem_targets: Array.isArray(env.theorem_targets) ? env.theorem_targets : ['thm_unfolding_step', 'thm_uncoupled_invariance', 'thm_conditional_non_disturbance', 'thm_open_future_or_capture'],
          loci,
          couplings,
          ...(unfoldingStep ? { unfolding_step: unfoldingStep } : {}),
          ...(graphTraj ? { trajectory: graphTraj } : {}),
        } : null));

        if (wasmMode === 'core_op3' || (wasmMode === 'auto' && coreAuditPayload)) {
          const res = json(core, 3, coreAuditPayload ?? env);
          wasmCheck = { engine: 'daoli_core_wasm', op: 3, executed: true, result: res };
        } else if (wasmMode === 'core_op4' || (wasmMode === 'auto' && coreMonitorPayload)) {
          const res = json(core, 4, coreMonitorPayload ?? env);
          wasmCheck = { engine: 'daoli_core_wasm', op: 4, executed: true, result: res };
        } else if (wasmMode === 'cgg_op14' || (wasmMode === 'auto' && cggOp14Bundle)) {
          const cggMod = await getCgg();
          const res = json(cggMod, 14, cggOp14Bundle ?? env);
          wasmCheck = { engine: 'daoli_cgg_wasm', op: 14, executed: true, result: res };
        }

        let normalizedVerdict = rawVerdict;
        let ok = true;
        if (fw1Violation) {
          normalizedVerdict = 'E-FW1-ETERNAL-PROMOTION';
          ok = false;
        } else if (fw2Violation) {
          normalizedVerdict = 'REJECTED_FW2';
          ok = false;
        } else if (unmappedGlyphs.length > 0 || env.has_open_locus === true) {
          normalizedVerdict = 'UNDECIDED_UNMAPPED_YET';
        } else if (wasmCheck?.result?.error) {
          normalizedVerdict = wasmCheck.result.error.code ?? 'REJECTED';
          ok = false;
        } else if (wasmCheck?.result?.verdict) {
          normalizedVerdict = wasmCheck.result.verdict;
          ok = wasmCheck.result.verdict !== 'REFUTED';
        } else if (wasmCheck?.result?.status) {
          normalizedVerdict = wasmCheck.result.status;
          ok = Boolean(wasmCheck.result.ok);
        } else if (/^(REFUTED|OBSTRUCTED|REJECTED|FIREWALL_BLOCKED)/i.test(rawVerdict)) {
          ok = false;
        }

        return {
          ok,
          mode: 'guard',
          schema_version: schemaVersion,
          stratum,
          raw_verdict: rawVerdict,
          verdict: normalizedVerdict,
          overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
          unmapped_glyphs: unmappedGlyphs,
          unfolding_state: unfoldingState,
          loci,
          couplings,
          unfolding_step: unfoldingStep,
          trajectory: graphTraj,
          wasm_check: wasmCheck,
          input_snapshot: coreMonitorPayload ?? env,
        };
      }
      case 'rosetta': {
        const index = await getRosettaIndex();
        const filter = (input && typeof input === 'object') ? input : { query: String(input ?? '') };
        const matches = filterRosettaEntries(index, filter);
        return {
          ok: true,
          mode: 'rosetta',
          verdict: `ROSETTA_INDEX_${matches.length}`,
          schema_version: index.schema_version,
          spec_stamps: index.spec_stamps,
          const_id_bands: index.const_id_bands,
          has_census: index.has_census,
          total_count: index.total_count,
          match_count: matches.length,
          entries: matches,
        };
      }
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
        const isDcert = isDcertBytes(certBytes);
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
        const { op: cggOp, payload } = selectCggOp(input, { lexicon_overlay, disambiguation_pin });
        const res = json(cggMod, cggOp, payload);
        if (cggOp === 15 && res?.ok === false && res?.error?.code === 'E-CGG-SYNTAX' && /Unknown op/i.test(String(res?.error?.message ?? ''))) {
          return {
            ok: false,
            cgg_op: 15,
            mode: 'op15_capability_missing',
            op15_supported: false,
            verdict: 'OP15_NOT_IN_WASM_BINARY',
            text: payload.text ?? String(input ?? ''),
            message: 'Loaded daoli_cgg_wasm does not yet expose Op 15 (Track 2B Fiber-Chart SPPF). JSON Wire (Op 12 / 13 / 14) is live; switch to a JSON Wire example or build Track 2B daoli_cgg_wasm for live Chinese SPPF parsing.',
            overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
            input_snapshot: payload,
          };
        }
        const lean4 = collectCggLean4(res);
        return {
          ...res,
          ...(lean4 ? { lean4 } : {}),
          ...(cggOp === 15 ? { mode: 'op15_live', op15_supported: true } : {}),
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
        const normRuntimeInput = Array.isArray(runtimeInput) ? Uint8Array.from(runtimeInput) : runtimeInput;
        const execOut = await executeWasmBytes(bytes, {
          execute,
          op,
          runtimeInput: normRuntimeInput,
          strictExports: false,
        });
        const result = { compiler, profile, byteLength: bytes.length, imports: execOut.imports, valid: true, audit, wasm: bytes };
        if (execute) {
          result.resultBytes = execOut.result_bytes;
          const type = audit.functions.find((f) => f.name === audit.entry)?.result_type;
          if (execOut.result_bytes.length === 8 && type !== 'Bytes' && type !== 'Nat' && execOut.result_i64 !== null) {
            result.result = execOut.result_i64;
          } else if (execOut.result_utf8 !== null) {
            result.result = execOut.result_utf8;
          } else {
            result.result = `${execOut.result_bytes.length} binary bytes`;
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
