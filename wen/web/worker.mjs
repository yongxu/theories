// Shared browser/Node handler (`PRC6` M4.3 + `PRC10` Path B+ IDE v2).
// Every WASM load & ABI check delegates to `../runtime/daoli_host.mjs` (0-import, 0-float, 4-export ABI).
import {
  createDaoliHost,
  decodeBase64,
  executeWasmBytes,
  fetchModuleBytes,
  instantiateBufferModule,
} from '../runtime/daoli_host.mjs';
import {
  runCore7Print,
  runSelfProofChain,
  runSitopCompare,
  runSitopTamper,
} from './living_worker_ops.mjs';

export { instantiateBufferModule };

const utf8 = new TextEncoder();
const decoder = new TextDecoder('utf-8', { fatal: true });

const DIST_MODULE_NAME = Object.freeze({
  core: 'daoli_core_wasm',
  daoli_core_wasm: 'daoli_core_wasm',
  kernel: 'daoli_kernel_wasm',
  daoli_kernel_wasm: 'daoli_kernel_wasm',
  'wen-kernel': 'wen-kernel',
  wen_kernel: 'wen-kernel',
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
  'wen-sitop': 'wen-sitop',
  wen_sitop: 'wen-sitop',
});

const HONEST_BOUNDARIES = Object.freeze({
  overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
  firewall_1: '验 ⊭ — Finite passing prefixes never certify eternal truth',
  firewall_2: '独 ⊭ — Dynamics laws (S1) never entail normative offers (S3)',
});

function hexToBytes32(hex) {
  const out = new Uint8Array(32);
  for (let i = 0; i < 32; i++) {
    out[i] = Number.parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

function formatHexPreview(bytes, limit = 48) {
  if (!bytes || !bytes.length) return '';
  const shown = bytes.subarray(0, Math.min(limit, bytes.length));
  const hex = Array.from(shown, (b) => b.toString(16).padStart(2, '0')).join(' ');
  return bytes.length > limit ? `${hex} … (+${bytes.length - limit} B)` : hex;
}

export function applyDcertTamper(certBytes, goalBytes, tamperMode = 'none', sha256HexFn = null) {
  const mode = typeof tamperMode === 'string' && tamperMode.trim() ? tamperMode.trim() : 'none';
  const mutCert = new Uint8Array(certBytes);
  const mutGoal = new Uint8Array(goalBytes);
  if (mode === 'none' || mode === 'budget') {
    return {
      certBytes: mutCert,
      goalBytes: mutGoal,
      tamper_applied: mode === 'budget' ? 'budget' : null,
      tamper_detail: mode === 'budget' ? 'Enforced tight max_alloc_bytes=16 memory budget on Op 5' : null,
    };
  }
  const sealWithSha = (buf) => {
    if (typeof sha256HexFn !== 'function' || buf.length < 38) return;
    const digestHex = sha256HexFn(buf.subarray(0, buf.length - 32));
    buf.set(hexToBytes32(digestHex), buf.length - 32);
  };
  if (mode === 'checksum') {
    if (mutCert.length > 38) {
      const off = Math.min(12, mutCert.length - 33);
      mutCert[off] ^= 0x01;
    } else if (mutCert.length > 0) {
      mutCert[0] ^= 0x01;
    }
    return {
      certBytes: mutCert,
      goalBytes: mutGoal,
      tamper_applied: 'checksum',
      tamper_detail: 'Flipped 1 payload bit in .dcert without re-sealing SHA-256 trailer',
    };
  }
  if (mode === 'root_goal') {
    if (mutGoal.length >= 42) {
      const dv = new DataView(mutGoal.buffer, mutGoal.byteOffset, mutGoal.byteLength);
      const oldRoot = dv.getUint32(10, true);
      dv.setUint32(10, (oldRoot ^ 0x00010001) >>> 0, true);
      sealWithSha(mutGoal);
    } else if (mutGoal.length > 0) {
      mutGoal[0] ^= 0x01;
    }
    return {
      certBytes: mutCert,
      goalBytes: mutGoal,
      tamper_applied: 'root_goal',
      tamper_detail: 'Corrupted expected root_id in .goal.dcert with re-sealed checksum',
    };
  }
  if (mode === 'taint_drop') {
    let patched = false;
    if (mutCert.length >= 56 && isDcertBytes(mutCert)) {
      const dv = new DataView(mutCert.buffer, mutCert.byteOffset, mutCert.byteLength);
      const tag = mutCert[18];
      if (tag >= 1 && tag <= 3) {
        const nameLen = dv.getUint32(23, true);
        const effOff = 35 + nameLen;
        if (effOff < mutCert.length - 32) {
          mutCert[effOff] = 4; // Stratum::U isolated reading inside logical bundle
          sealWithSha(mutCert);
          patched = true;
        }
      }
    }
    if (!patched && mutCert.length > 38) {
      mutCert[18] = 99;
      sealWithSha(mutCert);
    }
    return {
      certBytes: mutCert,
      goalBytes: mutGoal,
      tamper_applied: 'taint_drop',
      tamper_detail: patched
        ? 'Injected Stratum::U taint into first declaration in .dcert with re-sealed checksum'
        : 'Injected invalid declaration tag into .dcert with re-sealed checksum',
    };
  }
  throw new Error(`Unknown tamper mode: ${mode}`);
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

const WEN3_PRELUDE_ALIASES = new Map([
  ['然否', 'DBool'],
  ['否', 'bfalse'],
  ['然', 'btrue'],
  ['数', 'DNat'],
  ['零', 'zero'],
  ['继', 'DNat.succ'],
  ['加', 'dadd'],
  ['反', 'bnot'],
  ['兼', 'band'],
  ['同', 'DEq'],
  ['自同', 'refl'],
  ['悖', 'DFalse'],
  ['固', 'DTrue'],
  ['固然', 'trivial'],
  ['并', 'DAnd'],
  ['并证', 'conj'],
  ['择', 'DOr'],
  ['左择', 'inl'],
  ['右择', 'inr'],
  ['否命', 'Not'],
]);

const WEN3_DOTTED_ALIASES = new Map([
  ['然否.否', 'DBool.bfalse'],
  ['然否.然', 'DBool.btrue'],
  ['然否.归', 'DBool.rec'],
  ['数.零', 'DNat.zero'],
  ['数.继', 'DNat.succ'],
  ['数.归', 'DNat.rec'],
  ['同.自同', 'DEq.refl'],
  ['同.归', 'DEq.rec'],
  ['悖.归', 'DFalse.rec'],
  ['固.证', 'DTrue.intro'],
  ['固.归', 'DTrue.rec'],
  ['并.证', 'DAnd.conj'],
  ['并.归', 'DAnd.rec'],
  ['择.左', 'DOr.inl'],
  ['择.右', 'DOr.inr'],
  ['择.归', 'DOr.rec'],
]);

const WEN3_MODIFIERS = new Set(['偏', '透明', '不透明', 'partial', 'transparent', 'opaque']);
const isHanCharCode = (c) =>
  (c >= 0x3400 && c <= 0x9fff) || (c >= 0x20000 && c <= 0x2a6df);

export function projectUnifiedSurface(source, target) {
  if (typeof source !== 'string') return '';
  if (!['wen', 'zh', 'ascii'].includes(target)) return source;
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
  if (target !== 'wen') {
    wordMap.set('名', target === 'zh' ? '定义' : 'def');
    wordMap.set('术', target === 'zh' ? '定义' : 'def');
    wordMap.set('入', target === 'zh' ? '引入' : 'intro');
    wordMap.set('凡', target === 'zh' ? '凡' : 'forall');
    if (target === 'ascii') {
      wordMap.set('为', ':');
      wordMap.set('至', '->');
      wordMap.set('即', '->');
      wordMap.set('偏定', 'partial def');
      wordMap.set('偏术', 'partial def');
    }
  }
  let depth = 0;
  let expectDeclHead = true;
  let inProof = false;
  const symMap = target === 'ascii'
    ? new Map([['→', '->'], ['⊩', '|-'], ['∀', 'forall'], ['∃', 'exists'], ['λ', 'lam'], ['即且仅即', '<->'], ['同于', '=']])
    : new Map([['->', '→'], ['|-', '⊩'], ['forall', '∀'], ['exists', '∃'], ['lam', 'λ']]);
  const fullWidthAscii = new Map([
    ['（', '('], ['）', ')'], ['｛', '{'], ['｝', '}'],
    ['［', '['], ['］', ']'], ['；', ';'], ['：', ':'],
    ['，', ','], ['、', '; '], ['。', ';'],
  ]);

  let out = '';
  let i = 0;
  const n = source.length;
  while (i < n) {
    const ch = source[i];
    if (ch === '"' || ch === '\'') {
      const q = ch;
      const start = i++;
      while (i < n) {
        if (source[i] === '\\' && i + 1 < n) i += 2;
        else if (source[i] === q) { i++; break; }
        else i++;
      }
      out += source.slice(start, i);
      expectDeclHead = false;
      continue;
    }
    if (ch === '「' || ch === '『') {
      const open = ch;
      const close = ch === '「' ? '」' : '』';
      let quoteDepth = 1;
      const start = i++;
      while (i < n && quoteDepth > 0) {
        const c = source[i++];
        if (c === open) quoteDepth++;
        else if (c === close) quoteDepth--;
      }
      out += source.slice(start, i);
      expectDeclHead = false;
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
    if (ch === '{') {
      depth++;
      expectDeclHead = false;
    } else if (ch === '}') {
      depth = Math.max(0, depth - 1);
      if (depth === 0) {
        expectDeclHead = true;
        inProof = false;
      }
    } else if ((ch === ';' || ch === '。') && depth === 0) {
      expectDeclHead = true;
      inProof = false;
    }
    const four = source.slice(i, i + 4);
    const two = source.slice(i, i + 2);
    if (symMap.has(four)) {
      out += symMap.get(four);
      i += 4;
      expectDeclHead = false;
      continue;
    }
    if (symMap.has(two)) {
      out += symMap.get(two);
      i += 2;
      expectDeclHead = false;
      continue;
    }
    if (symMap.has(ch)) {
      out += symMap.get(ch);
      i += 1;
      expectDeclHead = false;
      continue;
    }
    if (target === 'ascii' && fullWidthAscii.has(ch)) {
      out += fullWidthAscii.get(ch);
      i += 1;
      if (ch === '。' || ch === '；') {
        expectDeclHead = true;
        inProof = false;
      } else if (ch !== '、') {
        expectDeclHead = false;
      }
      continue;
    }
    const code = ch.charCodeAt(0);
    if ((code >= 65 && code <= 90) || (code >= 97 && code <= 122) || ch === '_') {
      const prevChar = i > 0 ? source[i - 1] : '';
      const start = i++;
      while (i < n && /[A-Za-z0-9_]/.test(source[i])) i++;
      const w = source.slice(start, i);
      out += prevChar === '.' ? w : (symMap.get(w) ?? wordMap.get(w) ?? w);
      if (w === 'by') inProof = true;
      if (!WEN3_MODIFIERS.has(w)) expectDeclHead = false;
      continue;
    }
    if (isHanCharCode(code)) {
      const prevChar = i > 0 ? source[i - 1] : '';
      const start = i++;
      while (i < n && isHanCharCode(source.charCodeAt(i))) i++;
      const w = source.slice(start, i);
      if (target === 'ascii' && i < n && source[i] === '.') {
        let j = i + 1;
        while (j < n && isHanCharCode(source.charCodeAt(j))) j++;
        const dotted = `${w}.${source.slice(i + 1, j)}`;
        if (WEN3_DOTTED_ALIASES.has(dotted) && prevChar !== '之') {
          out += WEN3_DOTTED_ALIASES.get(dotted);
          i = j;
          expectDeclHead = false;
          continue;
        }
      }
      if (target === 'ascii' && w === '由' && prevChar !== '.' && prevChar !== '之' && source[i] !== '之') {
        if (source[i] === ' ') i++;
        continue;
      }
      if (w === '证' || w === '以证') inProof = true;
      let mapped;
      if (target === 'wen') {
        mapped = w === '引' && depth === 0 ? importDst : (wordMap.get(w) ?? w);
      } else if (w === '引') {
        mapped = (depth === 0 && !inProof) ? importDst : (wordMap.get('引') ?? w);
      } else if (w === '型') {
        mapped = expectDeclHead
          ? (target === 'ascii' ? 'inductive' : '归纳')
          : (target === 'ascii' ? 'Type' : '型');
      } else if (w === '函') {
        mapped = expectDeclHead
          ? (target === 'ascii' ? 'fn' : '定义')
          : (target === 'ascii' ? 'fun' : '函');
      } else if (target === 'ascii' && WEN3_PRELUDE_ALIASES.has(w) && prevChar !== '.' && prevChar !== '之' && source[i] !== '之') {
        mapped = WEN3_PRELUDE_ALIASES.get(w);
      } else {
        mapped = wordMap.get(w) ?? w;
      }
      out += mapped;
      if (!WEN3_MODIFIERS.has(w)) expectDeclHead = false;
      continue;
    }
    out += ch;
    if (ch === ';') {
      expectDeclHead = depth === 0;
      if (depth === 0) inProof = false;
    } else if (!/\s/.test(ch)) {
      expectDeclHead = false;
    }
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

const CGG_ENVELOPE_KEYS = new Set(['op', 'payload', 'kind', 'mode', 'replay_trace']);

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

const OVERLAY_STRATUM_RANK = Object.freeze({ S1: 1, S2: 2, S3: 3, U: 4 });
const STATIC_FW2_FLOORS = Object.freeze({
  '义': 'S3',
  '勿': 'S3',
  '向': 'S3',
  '宜': 'S3',
  '常@gang': 'S3',
  '常@纲': 'S3',
  '应': 'S3',
  '应当': 'S3',
  '应该': 'S3',
  '当': 'S3',
  '当@deontic': 'S3',
  '当@应': 'S3',
  '必须': 'S3',
  '愿': 'S3',
  '敢': 'S3',
  '欲': 'S3',
  '生生': 'S3',
});

// Pure deterministic helper matching `daoli/semantic_compiler/interactive.py` (0 floats, 0 DOM deps):
// defaults omitted `stratum` to `"S2"` and enforces the FW2 client guard forbidding `lean_anchors` on `S3`/`U`
// and forbidding downgrades of static `S3`/`U` glyphs below their static floor.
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

  const staticFloor = STATIC_FW2_FLOORS[glyphClean];
  if (staticFloor && OVERLAY_STRATUM_RANK[stratumClean] < OVERLAY_STRATUM_RANK[staticFloor]) {
    throw new Error(`E-FW2-SMUGGLE: cannot downgrade statically ${staticFloor} glyph \`${glyphClean}\` to stratum \`${stratumClean}\``);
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

export function materializeOverlayToClassicalElab(entries) {
  if (!Array.isArray(entries) || entries.length === 0) return '';
  const lines = [];
  for (const raw of entries) {
    const entry = buildInteractiveOverlayEntry({
      ...raw,
      provenance: raw?.provenance ?? 'interactive_overlay',
    });
    if (entry.stratum === 'S3') {
      lines.push(`愿 ${entry.glyph} 曰 「${entry.glyph}者，愿也。」。`);
    } else if (entry.stratum === 'U') {
      lines.push(`读 ${entry.glyph} 曰 「${entry.glyph}者，读也。」。`);
    } else {
      lines.push(`域 ${entry.glyph}。`);
    }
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
  const out = { ...rawOverlay };
  let hasEntries = false;
  if (rawOverlay.custom_entries !== undefined && rawOverlay.custom_entries !== null) {
    if (!Array.isArray(rawOverlay.custom_entries)) {
      throw new Error('lexicon_overlay.custom_entries must be an array');
    }
    const normalizedEntries = rawOverlay.custom_entries.map((item) => buildInteractiveOverlayEntry(item));
    out.custom_entries = normalizedEntries;
    hasEntries = normalizedEntries.length > 0;
  }
  const hasOtherKeys = Object.keys(rawOverlay).some((k) => k !== 'custom_entries' && rawOverlay[k] !== undefined && rawOverlay[k] !== null);
  if (!hasOtherKeys && !hasEntries) return null;
  return out;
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

function findNonIntegerNumberPath(val, path = '$') {
  if (typeof val === 'number') {
    if (!Number.isFinite(val) || !Number.isInteger(val)) return `${path}=${val}`;
    return null;
  }
  if (Array.isArray(val)) {
    for (let i = 0; i < val.length; i++) {
      const hit = findNonIntegerNumberPath(val[i], `${path}[${i}]`);
      if (hit) return hit;
    }
    return null;
  }
  if (val && typeof val === 'object') {
    for (const [k, v] of Object.entries(val)) {
      const hit = findNonIntegerNumberPath(v, `${path}.${k}`);
      if (hit) return hit;
    }
  }
  return null;
}

function parseExactRational(v) {
  if (typeof v === 'number') {
    if (!Number.isFinite(v) || !Number.isInteger(v)) return null;
    return { num: BigInt(v), den: 1n };
  }
  if (typeof v !== 'string') return null;
  const s = v.trim();
  const m = /^(-?\d+)(?:\/([1-9]\d*))?$/.exec(s);
  if (!m) return null;
  return { num: BigInt(m[1]), den: m[2] ? BigInt(m[2]) : 1n };
}

function isExactRationalValue(v) {
  return parseExactRational(v) !== null;
}

function compareExactRationals(a, b) {
  const pa = parseExactRational(a);
  const pb = parseExactRational(b);
  if (!pa || !pb) return null;
  const lhs = pa.num * pb.den;
  const rhs = pb.num * pa.den;
  return lhs < rhs ? -1 : (lhs > rhs ? 1 : 0);
}

function buildConnectedQNodeTrajectory(normSteps) {
  if (!Array.isArray(normSteps) || !normSteps.length) {
    return {
      nodes: ['q0', 'q1'],
      initial: 'q0',
      transitions: [['q0', 'q1'], ['q1', 'q0']],
      viable_nodes: ['q0', 'q1'],
      captured_basin: [],
    };
  }
  const anyCapture = normSteps.some(
    (s) => s?.open_future?.branch === 'captured_basin' || Boolean(s?.open_future?.self_sealing_detected),
  );
  const lastOf = normSteps[normSteps.length - 1]?.open_future ?? {};
  const viableNodes = Array.isArray(lastOf.viable_nodes) ? lastOf.viable_nodes.map(String) : [];
  const capturedBasin = Array.isArray(lastOf.captured_basin) ? lastOf.captured_basin.map(String) : [];

  if (anyCapture) {
    const capSet = capturedBasin.length ? capturedBasin : ['q0', 'captured'];
    const vSet = viableNodes.filter((n) => !capSet.includes(n));
    const nodes = [...new Set(['q0', 'captured', ...vSet, ...capSet])];
    const transitions = [['q0', capSet[0]], ...capSet.map((cn) => [cn, cn])];
    return {
      nodes,
      initial: nodes.includes('q0') ? 'q0' : capSet[0],
      transitions,
      viable_nodes: vSet,
      captured_basin: capSet,
    };
  }

  const vOut = viableNodes.length ? viableNodes : ['q0', 'q1'];
  const nodes = [...new Set(['q0', 'q1', ...vOut])];
  const extraTransitions = vOut.filter((n) => n !== 'q0' && n !== 'q1').map((n) => ['q1', n]);
  return {
    nodes,
    initial: 'q0',
    transitions: [['q0', 'q1'], ['q1', 'q0'], ...extraTransitions],
    viable_nodes: vOut,
    captured_basin: [],
  };
}

const STRATUM_RANK = Object.freeze({ S1: 1, S2: 2, S3: 3, U: 4 });
const VALID_TRACE_VERDICTS = new Set(['OBSTRUCTED', 'REFUTED', 'PASS_IN_FINITE_WINDOW', 'UNDECIDED', 'UNDECIDED_UNMAPPED_YET']);
const FORBIDDEN_TRACE_VERDICTS = new Set(['ETERNAL_PROVED', 'ETERNAL_VALID', 'VALID', 'CERTIFIED', 'CERTIFIED_ETERNAL', 'PROVED_UNIVERSAL', 'VERIFIED_TRUE']);

export function validateAndNormalizeTraceEnvelope(rawInput) {
  const rawText = typeof rawInput === 'string' ? rawInput : null;
  if (rawText && hasJsonFloatLiteral(rawText)) {
    return {
      ok: false,
      mode: 'guard',
      trace_mode: true,
      schema: 'daoli-trace-v1',
      verdict: 'COMPILE_ERROR:FLOAT_FORBIDDEN',
      stratum: 'S2',
      overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
      error: { code: 'COMPILE_ERROR:FLOAT_FORBIDDEN', message: 'Floating-point literals are forbidden in daoli-trace-v1 envelopes; use integers or exact "p/q" strings.' },
    };
  }
  const env = rawText ? JSON.parse(rawText) : rawInput;
  if (!env || typeof env !== 'object' || Array.isArray(env)) {
    throw new Error('daoli-trace-v1 envelope must be a JSON object');
  }
  const floatHit = findNonIntegerNumberPath(env);
  if (floatHit) {
    return {
      ok: false,
      mode: 'guard',
      trace_mode: true,
      schema: 'daoli-trace-v1',
      verdict: 'COMPILE_ERROR:FLOAT_FORBIDDEN',
      stratum: String(env.stratum ?? 'S2'),
      overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
      error: { code: 'COMPILE_ERROR:FLOAT_FORBIDDEN', message: `Floating-point number forbidden in daoli-trace-v1 at ${floatHit}` },
    };
  }

  const obj = env.observable_object && typeof env.observable_object === 'object' ? env.observable_object : {};
  const steps = Array.isArray(env.steps) ? env.steps : [];
  const stratum = String(env.stratum ?? obj.stratum ?? 'S2');
  const rawVerdict = String(env.verdict ?? env.status ?? 'UNDECIDED');
  const topAnchors = Array.isArray(env.lean_anchors) ? env.lean_anchors : [];
  const objOffers = Array.isArray(obj.normative_offers) ? obj.normative_offers : [];
  const objReadings = Array.isArray(obj.isolated_readings) ? obj.isolated_readings : [];
  const objLoci = Array.isArray(obj.loci) ? obj.loci : [];
  const objObsFam = Array.isArray(obj.observation_family) ? obj.observation_family : [];

  let fw1Violation =
    env.certify_eternal === true ||
    FORBIDDEN_TRACE_VERDICTS.has(rawVerdict.toUpperCase()) ||
    /^(CERTIFIED|ETERNAL|PROVED_ETERNAL)/i.test(rawVerdict) ||
    (env.overall_certification && env.overall_certification !== 'NEVER_CERTIFIED_BY_FINITE_LOGS') ||
    (env.op14_multi_step_receipt?.overall_certification && env.op14_multi_step_receipt.overall_certification !== 'NEVER_CERTIFIED_BY_FINITE_LOGS');

  if (!fw1Violation) {
    for (const s of steps) {
      if (s?.overall_certification !== undefined && s.overall_certification !== 'NEVER_CERTIFIED_BY_FINITE_LOGS') {
        fw1Violation = true;
        break;
      }
      if (s?.taint?.overall_certification !== undefined && s.taint.overall_certification !== 'NEVER_CERTIFIED_BY_FINITE_LOGS') {
        fw1Violation = true;
        break;
      }
    }
  }

  if (fw1Violation) {
    return {
      ...env,
      ok: false,
      mode: 'guard',
      trace_mode: true,
      schema: 'daoli-trace-v1',
      stratum,
      verdict: 'E-FW1-ETERNAL-PROMOTION',
      overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
      error: { code: 'E-FW1-ETERNAL-PROMOTION', message: 'Firewall 1 (验 ⊭): finite trace logs cannot certify eternal truth.' },
    };
  }

  let fw2Error = null;
  if ((stratum === 'S3' || stratum === 'U') && topAnchors.length > 0) {
    fw2Error = `Firewall 2 (独 ⊭): stratum ${stratum} trace cannot declare lean_anchors.`;
  }
  if (!fw2Error && objOffers.some((o) => Array.isArray(o?.lean_anchors) && o.lean_anchors.length > 0)) {
    fw2Error = 'Firewall 2 (独 ⊭): S3 normative_offers must keep lean_anchors == [].';
  }
  if (!fw2Error && objReadings.some((r) => Array.isArray(r?.lean_anchors) && r.lean_anchors.length > 0)) {
    fw2Error = 'Firewall 2 (E-READ-IMPORT): U isolated_readings must keep lean_anchors == [].';
  }
  if (!fw2Error && objLoci.some((l) => (l?.epistemic_stratum === 'S3' || l?.epistemic_stratum === 'U' || l?.stratum === 'S3' || l?.stratum === 'U') && Array.isArray(l?.lean_anchors) && l.lean_anchors.length > 0)) {
    fw2Error = 'Firewall 2 (独 ⊭): S3/U observable_object.loci cannot declare lean_anchors.';
  }
  if (!fw2Error && objObsFam.some((o) => (o?.stratum === 'S3' || o?.stratum === 'U') && Array.isArray(o?.lean_anchors) && o.lean_anchors.length > 0)) {
    fw2Error = 'Firewall 2 (独 ⊭): S3/U observable_object.observation_family cannot declare lean_anchors.';
  }
  if (!fw2Error && stratum === 'U' && Boolean(env.imported_into_logic)) {
    fw2Error = 'Firewall 2 (E-READ-IMPORT): stratum U cannot be imported into logic.';
  }

  let ratError = null;
  for (const ch of (Array.isArray(obj.support_channels) ? obj.support_channels : [])) {
    for (const k of ['capacity', 'initial_reserve', 'floor']) {
      if (ch?.[k] !== undefined && !isExactRationalValue(ch[k])) {
        ratError = `Non-rational value in observable_object.support_channels.${k}: ${String(ch[k])}`;
        break;
      }
    }
    if (ratError) break;
  }
  if (!ratError && env.summary && typeof env.summary === 'object') {
    for (const k of ['final_reserve_rat', 'final_headroom_rat']) {
      if (env.summary[k] !== undefined && !isExactRationalValue(env.summary[k])) {
        ratError = `Non-rational value in summary.${k}: ${String(env.summary[k])}`;
        break;
      }
    }
  }

  let depletedError = null;
  let hasOpenLocus = Boolean(env.summary?.has_open_locus || env.has_open_locus);
  const objUnmapped = Array.isArray(obj.unmapped_slots) ? obj.unmapped_slots : [];
  if (objUnmapped.length > 0) hasOpenLocus = true;

  const prevVarStrata = new Map();
  const prevVarOffers = new Map();
  let anyStepOffer = false;

  const normSteps = steps.map((s, idx) => {
    const taint = s?.taint && typeof s.taint === 'object' ? s.taint : {};
    const stepStratum = String(taint.step_stratum ?? stratum);
    const stepAnchors = Array.isArray(taint.lean_anchors) ? taint.lean_anchors : [];
    const varTaints = taint.var_taints && typeof taint.var_taints === 'object' ? taint.var_taints : {};
    const metaQuoteIsolated = Boolean(taint.meta_quote_isolated || taint.meta_quote);

    if (!fw2Error && stepStratum === 'U' && stratum !== 'U') {
      fw2Error = `Firewall 2 (E-READ-IMPORT): step #${idx} has stratum U under trace stratum ${stratum}.`;
    }
    if (!fw2Error && stepStratum !== 'U' && stratum !== 'U' && (STRATUM_RANK[stepStratum] ?? 0) > (STRATUM_RANK[stratum] ?? 0)) {
      fw2Error = `Firewall 2 (E-FW2-TAINT-DROP): trace stratum ${stratum} is lower than step #${idx} stratum ${stepStratum}.`;
    }

    let sawUVar = false;
    let sawNonUVar = false;
    let stepVarOffers = false;

    for (const [vk, vt] of Object.entries(varTaints)) {
      const vs = String(vt?.stratum ?? 'S2');
      const va = Array.isArray(vt?.lean_anchors) ? vt.lean_anchors : [];
      const vo = Array.isArray(vt?.offers) ? vt.offers : [];
      const vMetaQuote = Boolean(vt?.meta_quote || metaQuoteIsolated);
      if (vo.length > 0) {
        stepVarOffers = true;
        anyStepOffer = true;
      }
      if (!fw2Error && (vs === 'S3' || vs === 'U' || vo.length > 0) && va.length > 0) {
        fw2Error = `Firewall 2 (独 ⊭): variable ${vk} [${vs}] cannot carry lean_anchors.`;
      }
      if (!fw2Error && vs === 'S1' && vo.length > 0) {
        fw2Error = `Firewall 2 (E-FW2-TAINT-DROP): variable ${vk} at S1 cannot carry normative offers.`;
      }
      if (vs === 'U') {
        sawUVar = true;
      } else {
        if (!vMetaQuote) sawNonUVar = true;
        if (!fw2Error && stepStratum !== 'U' && (STRATUM_RANK[vs] ?? 0) > (STRATUM_RANK[stepStratum] ?? 0)) {
          fw2Error = `Firewall 2 (E-FW2-TAINT-DROP): step #${idx} attempts ${vs} -> ${stepStratum} taint drop via ${vk}.`;
        }
      }
      if (!fw2Error && prevVarStrata.has(vk)) {
        const prevSt = prevVarStrata.get(vk);
        if ((prevSt === 'U') !== (vs === 'U')) {
          fw2Error = `Firewall 2 (E-READ-IMPORT): variable ${vk} cannot cross U-isolation boundary (${prevSt} -> ${vs}).`;
        } else if (prevSt !== 'U' && (STRATUM_RANK[vs] ?? 0) < (STRATUM_RANK[prevSt] ?? 0)) {
          fw2Error = `Firewall 2 (E-FW2-TAINT-DROP): variable ${vk} taint dropped from ${prevSt} to ${vs} at step #${idx}.`;
        }
        const prevOffers = prevVarOffers.get(vk);
        if (!fw2Error && prevOffers) {
          for (const off of prevOffers) {
            if (!vo.includes(off)) {
              fw2Error = `Firewall 2 (E-FW2-TAINT-DROP): variable ${vk} dropped normative offer ${off} at step #${idx}.`;
              break;
            }
          }
        }
      }
      prevVarStrata.set(vk, vs);
      prevVarOffers.set(vk, new Set(vo));
      if (vt?.unmapped_yet) hasOpenLocus = true;
    }

    // Cross-step omitted-variable monotonicity: an omitted non-U variable cannot have its stratum dropped below prevSt
    if (!fw2Error) {
      for (const [prevVk, prevSt] of prevVarStrata.entries()) {
        if (!Object.prototype.hasOwnProperty.call(varTaints, prevVk)) {
          if (prevSt !== 'U' && (stepStratum === 'U' || (STRATUM_RANK[stepStratum] ?? 0) < (STRATUM_RANK[prevSt] ?? 0))) {
            fw2Error = `Firewall 2 (E-FW2-TAINT-DROP): variable ${prevVk} (${prevSt}) omitted while step #${idx} dropped to ${stepStratum}.`;
            break;
          }
        }
      }
    }

    if (!fw2Error && sawUVar && sawNonUVar && !metaQuoteIsolated) {
      fw2Error = `Firewall 2 (E-READ-IMPORT): step #${idx} mixes U and S1/S2/S3 variables without META_QUOTE.`;
    }
    if (!fw2Error && sawUVar && !sawNonUVar && stepStratum !== 'U') {
      fw2Error = `Firewall 2 (E-READ-IMPORT): step #${idx} has U variables under step_stratum=${stepStratum}.`;
    }
    if (!fw2Error && stepStratum === 'U' && sawNonUVar && !metaQuoteIsolated) {
      fw2Error = `Firewall 2 (E-READ-IMPORT): step #${idx} mixes step_stratum='U' with non-U variables.`;
    }
    if (!fw2Error && (stepStratum === 'S3' || stepStratum === 'U' || stepVarOffers) && stepAnchors.length > 0) {
      fw2Error = `Firewall 2 (独 ⊭): step #${idx} stratum ${stepStratum} must lock lean_anchors == [].`;
    }

    const fiber = s?.fiber && typeof s.fiber === 'object' ? s.fiber : {};
    if (!ratError && fiber.mass_outside_floor_rat !== undefined && !isExactRationalValue(fiber.mass_outside_floor_rat)) {
      ratError = `Non-rational value in steps[${idx}].fiber.mass_outside_floor_rat: ${String(fiber.mass_outside_floor_rat)}`;
    }

    const sf = s?.support_flow && typeof s.support_flow === 'object' ? s.support_flow : {};
    for (const k of ['reserve_before', 'reserve_after', 'floor', 'inflow', 'outflow', 'net_delta', 'headroom']) {
      if (!ratError && sf[k] !== undefined && !isExactRationalValue(sf[k])) {
        ratError = `Non-rational value in steps[${idx}].support_flow.${k}: ${String(sf[k])}`;
      }
    }
    if (!ratError && sf.channel_deltas && typeof sf.channel_deltas === 'object') {
      for (const [ck, cv] of Object.entries(sf.channel_deltas)) {
        if (!isExactRationalValue(cv)) {
          ratError = `Non-rational value in steps[${idx}].support_flow.channel_deltas[${ck}]: ${String(cv)}`;
          break;
        }
      }
    }

    const of = s?.open_future && typeof s.open_future === 'object' ? s.open_future : {};
    if (!ratError && !depletedError && sf.reserve_after !== undefined && sf.floor !== undefined) {
      const cmp = compareExactRationals(sf.reserve_after, sf.floor);
      const hasViable = Array.isArray(of.viable_nodes) && of.viable_nodes.length > 0;
      const hasBasin = Array.isArray(of.captured_basin) && of.captured_basin.length > 0;
      if (cmp !== null && cmp < 0 && hasViable && !hasBasin) {
        depletedError = `Reserve depleted at step #${idx} (${sf.reserve_after} < ${sf.floor}) while open_future claims viable_nodes without captured_basin.`;
      }
    }

    const bm = s?.boundary_and_monitor && typeof s.boundary_and_monitor === 'object' ? s.boundary_and_monitor : {};
    if (!ratError && bm.wealth_rat !== undefined && bm.wealth_rat !== null && !isExactRationalValue(bm.wealth_rat)) {
      ratError = `Non-rational value in steps[${idx}].boundary_and_monitor.wealth_rat: ${String(bm.wealth_rat)}`;
    }
    if (bm.has_open_locus || (Array.isArray(bm.unmapped_slots) && bm.unmapped_slots.length) || taint.has_unmapped_yet) {
      hasOpenLocus = true;
    }
    return {
      ...s,
      step_index: s?.step_index ?? idx,
      overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
      taint: {
        ...taint,
        step_stratum: stepStratum,
        overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
        lean_anchors: (stepStratum === 'S3' || stepStratum === 'U') ? [] : stepAnchors,
      },
      boundary_and_monitor: {
        boundary_marker: bm.boundary_marker ?? obj.open_boundary_marker ?? '界外: 依然未知',
        ...bm,
      },
    };
  });

  if (!fw2Error && (stratum === 'S3' || stratum === 'U' || objOffers.length > 0 || anyStepOffer) && topAnchors.length > 0) {
    fw2Error = `Firewall 2 (独 ⊭): stratum ${stratum} / active normative offer cannot declare lean_anchors.`;
  }

  if (ratError) {
    return {
      ...env,
      ok: false,
      mode: 'guard',
      trace_mode: true,
      schema: 'daoli-trace-v1',
      stratum,
      verdict: 'E-TRACE-RATIONAL',
      overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
      error: { code: 'E-TRACE-RATIONAL', message: ratError },
    };
  }
  if (fw2Error) {
    return {
      ...env,
      ok: false,
      mode: 'guard',
      trace_mode: true,
      schema: 'daoli-trace-v1',
      stratum,
      verdict: 'REJECTED_FW2',
      overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
      error: { code: 'REJECTED_FW2', message: fw2Error },
    };
  }
  if (depletedError) {
    return {
      ...env,
      ok: false,
      mode: 'guard',
      trace_mode: true,
      schema: 'daoli-trace-v1',
      stratum,
      verdict: 'REJECTED_RESERVE_DEPLETED',
      overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
      error: { code: 'REJECTED_RESERVE_DEPLETED', message: depletedError },
    };
  }

  const normalizedVerdict = VALID_TRACE_VERDICTS.has(rawVerdict)
    ? rawVerdict
    : (hasOpenLocus ? 'UNDECIDED' : 'PASS_IN_FINITE_WINDOW');
  const couplings = normalizeCouplingsList(obj.couplings ?? env.couplings);
  const loci = normalizeLociList(obj.loci ?? env.loci, couplings);
  const lastStep = normSteps[normSteps.length - 1];
  const lastFlow = lastStep?.support_flow ?? {};
  const graphTraj = env.trajectory ?? (normSteps.length ? buildConnectedQNodeTrajectory(normSteps) : null);

  const summary = {
    total_steps: normSteps.length,
    max_stratum: stratum,
    has_open_locus: hasOpenLocus,
    any_blindness_witnessed: normSteps.some((s) => Boolean(s?.fiber?.quotient_blindness_witnessed)),
    any_backaction: normSteps.some((s) => Boolean(s?.coupling?.backaction_witness || !s?.coupling?.conditional_non_disturbance_ok)),
    any_capture: normSteps.some((s) => Boolean(s?.open_future?.self_sealing_detected || s?.open_future?.branch === 'captured_basin')),
    any_ker_model_collision: normSteps.some((s) => Boolean(s?.boundary_and_monitor?.ker_pi_model_collision)),
    widening_events: normSteps.filter((s) => s?.boundary_and_monitor?.widening_action === '拓界_INTERFACE_WIDENING').length,
    final_reserve_rat: lastFlow.reserve_after ?? '0/1',
    final_headroom_rat: lastFlow.headroom ?? '0/1',
    ...(env.summary && typeof env.summary === 'object' ? env.summary : {}),
    has_open_locus: hasOpenLocus,
  };

  return {
    ...env,
    ok: !/^(REFUTED|OBSTRUCTED|REJECTED)/i.test(normalizedVerdict),
    mode: 'guard',
    trace_mode: true,
    schema: 'daoli-trace-v1',
    base_obs_schema: env.base_obs_schema ?? 'daoli-obs-v1',
    stratum,
    verdict: normalizedVerdict,
    overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
    lean_anchors: (stratum === 'S3' || stratum === 'U' || objOffers.length > 0 || anyStepOffer) ? [] : topAnchors,
    observable_object: {
      open_boundary_marker: '界外: 依然未知',
      unmapped_slots: objUnmapped,
      ...obj,
    },
    steps: normSteps,
    summary,
    loci,
    couplings,
    unfolding_state: { loci, couplings, ...(graphTraj ? { trajectory: graphTraj } : {}) },
    trajectory: graphTraj,
    unmapped_glyphs: objUnmapped,
  };
}

export function buildOp14MultiStepBundle(trace) {
  const obj = trace?.observable_object ?? {};
  const steps = Array.isArray(trace?.steps) ? trace.steps : [];
  const couplings = normalizeCouplingsList(obj.couplings ?? trace?.couplings);
  const loci = normalizeLociList(obj.loci ?? trace?.loci, couplings).map((l) => ({
    id: l.id ?? l.locus_id ?? 'locus',
    kind: l.kind ?? 'entity',
    attrs: l.attrs ?? {},
    allowed: l.allowed_transitions ?? l.allowed ?? [],
    blocked: l.blocked_transitions ?? l.blocked ?? [],
  }));
  let anyNonClassical = false;
  let anyClaimNd = false;
  const allUnmapped = [...(Array.isArray(obj.unmapped_slots) ? obj.unmapped_slots : [])];
  const op14Steps = steps.map((s, idx) => {
    const cpl = s.coupling ?? {};
    const cActive = Array.isArray(cpl.couplings_active) ? cpl.couplings_active : couplings;
    if (cActive.some((c) => c?.is_classical === false)) anyNonClassical = true;
    if (cpl.claim_non_disturbance) anyClaimNd = true;
    for (const u of (Array.isArray(s.boundary_and_monitor?.unmapped_slots) ? s.boundary_and_monitor.unmapped_slots : [])) {
      if (!allUnmapped.includes(u)) allUnmapped.push(u);
    }
    const stepPreOk = !(
      Boolean(s.fiber?.quotient_blindness_witnessed) ||
      cpl.uncoupled_invariance_ok === false ||
      cpl.conditional_non_disturbance_ok === false
    );
    const preconditionsHold = s.preconditions_hold !== undefined ? Boolean(s.preconditions_hold) : stepPreOk;
    const expectedAdmissible = s.expected_step_admissible !== undefined ? Boolean(s.expected_step_admissible) : preconditionsHold;
    return {
      step_index: s.step_index ?? idx,
      verb: s.verb ?? '行',
      preconditions_hold: preconditionsHold,
      expected_step_admissible: expectedAdmissible,
      mutated_loci: Array.isArray(cpl.mutated_loci) ? cpl.mutated_loci : [],
      observed_locus: cpl.observed_locus ?? loci[0]?.id ?? '_obs_unselected',
      coupled_loci: Array.isArray(cpl.coupled_loci) ? cpl.coupled_loci : [],
      causal_edges: Array.isArray(cpl.causal_edges) ? cpl.causal_edges : [],
      claim_non_disturbance: Boolean(cpl.claim_non_disturbance),
      couplings: cActive,
      ...(s.support_flow?.reserve_before !== undefined ? { reserve_before: String(s.support_flow.reserve_before) } : {}),
      ...(s.support_flow?.reserve_after !== undefined ? { reserve_after: String(s.support_flow.reserve_after) } : {}),
      ...(s.support_flow?.floor !== undefined ? { floor: String(s.support_flow.floor) } : {}),
    };
  });

  const lastOp14Step = op14Steps[op14Steps.length - 1] ?? null;
  const unfoldingStep = lastOp14Step
    ? {
        verb: lastOp14Step.verb,
        preconditions_hold: lastOp14Step.preconditions_hold,
        expected_step_admissible: lastOp14Step.expected_step_admissible,
        mutated_loci: lastOp14Step.mutated_loci,
        observed_locus: lastOp14Step.observed_locus,
        coupled_loci: lastOp14Step.coupled_loci,
        causal_edges: lastOp14Step.causal_edges,
      }
    : {
        verb: 'observe',
        preconditions_hold: true,
        expected_step_admissible: true,
        mutated_loci: [],
        observed_locus: loci[0]?.id ?? '_obs_unselected',
        coupled_loci: [],
        causal_edges: [],
      };

  const traj = buildConnectedQNodeTrajectory(steps);
  const stratum = ['S1', 'S2', 'S3', 'U'].includes(trace?.stratum) ? trace.stratum : 'S2';
  return {
    schema_version: 'cgg-wall3-v1',
    stratum,
    lean_anchors: stratum === 'S1' && Array.isArray(trace?.lean_anchors) ? trace.lean_anchors : [],
    unmapped_slots: allUnmapped,
    export_lean: Boolean(trace?.export_lean ?? false),
    claim_non_disturbance: anyClaimNd && !anyNonClassical,
    theorem_targets: ['thm_unfolding_step', 'thm_uncoupled_invariance', 'thm_conditional_non_disturbance', 'thm_open_future_or_capture'],
    loci: loci.length ? loci : [{ id: 'system', kind: 'entity', attrs: {}, allowed: [], blocked: [] }],
    couplings,
    unfolding_step: unfoldingStep,
    trajectory: traj,
    ...(op14Steps.length ? { steps: op14Steps } : {}),
  };
}

export function buildTraceFromOp15Result(text, op15Res) {
  const stratum = ['S1', 'S2', 'S3', 'U'].includes(op15Res?.stratum) ? op15Res.stratum : 'S1';
  const fate = String(op15Res?.fate ?? (op15Res?.projected_triggered ? 'PROJECTED' : 'INTACT'));
  const unmapped = Array.isArray(op15Res?.unmapped_glyphs) ? op15Res.unmapped_glyphs : [];
  const obligations = Array.isArray(op15Res?.blindness_obligations) ? op15Res.blindness_obligations : [];
  const witnessed = Boolean(op15Res?.quotient_blindness_witnessed);
  const hasOpen = unmapped.length > 0 || fate === 'OPEN_LOCUS' || op15Res?.status === 'UNDECIDED_UNMAPPED_YET';
  const traceVerdict = op15Res?.ok === false
    ? 'REFUTED'
    : (witnessed ? 'OBSTRUCTED' : (hasOpen ? 'UNDECIDED' : 'PASS_IN_FINITE_WINDOW'));
  const lossLedger = obligations.map((o, idx) => ({
    item_id: `${o?.operator ?? 'op'}_${o?.target ?? idx}`,
    status: 'COARSENED',
    before_fiber: [String(o?.target ?? 'state'), 'full_fiber'],
    after_fiber: [String(o?.target ?? 'state')],
    blindness_witness: witnessed ? { state_a: 's_ok', state_b: 's_blind', equal_image: { key: String(o?.target ?? 'obs') }, opposite_guard: [true, false] } : null,
    note: String(o?.witness_required ?? 'unfolding_fiber_collision'),
  }));
  if (!lossLedger.length && (witnessed || fate === 'PROJECTED')) {
    lossLedger.push({
      item_id: 'op15_quotient_projection',
      status: 'COARSENED',
      before_fiber: ['state', 'full_fiber'],
      after_fiber: ['state'],
      blindness_witness: witnessed ? { state_a: 's_ok', state_b: 's_blind', equal_image: { key: 'projection' }, opposite_guard: [true, false] } : null,
      note: 'Op 15 quotient projection blindness witness',
    });
  }
  const fiberAction = fate === 'PROJECTED'
    ? 'COARSENED'
    : (fate === 'SEVERED' ? 'SEVERED' : (fate === 'OPEN_LOCUS' ? 'OPEN_LOCUS' : 'PRESERVED'));
  const stepEntry = {
    step_index: 0,
    from_state: 'q0',
    to_state: 'q1',
    verb: String(op15Res?.alternatives?.[0]?.ast?.label ?? text.slice(0, 8) ?? '语'),
    overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
    fiber: {
      fiber_action: fiberAction,
      fate,
      loss_ledger: lossLedger,
      quotient_blindness_witnessed: witnessed,
      mass_outside_floor_rat: '0/1',
    },
    coupling: {
      couplings_active: [{ observer: 'observer', observed: 'observed', fiber_map: [['text', 'parsed']], disturbance: [], is_classical: true }],
      mutated_loci: ['observed'],
      observed_locus: 'observer',
      claim_non_disturbance: true,
      uncoupled_invariance_ok: true,
      conditional_non_disturbance_ok: true,
      backaction_witness: null,
    },
    oplax_seam: {
      chi_tag: fate === 'INTACT' ? 'STRICT_ISO' : 'OPLAX_LAX',
      beck_chevalley_holds: fate === 'INTACT',
      chi_inv_admissible: false,
      fiber_cardinality_before: Math.max(1, Number(op15Res?.parse_count ?? 1)),
      fiber_cardinality_after: 1,
      seam_witness: null,
    },
    support_flow: {
      reserve_before: '1/1',
      reserve_after: '1/1',
      floor: '1/4',
      inflow: '0/1',
      outflow: '0/1',
      net_delta: '0/1',
      headroom: '3/4',
      depleted: false,
      channel_deltas: {},
    },
    open_future: {
      branch: hasOpen ? 'undecided' : 'open_future',
      ag_ef_viable: !hasOpen,
      viable_nodes: hasOpen ? [] : ['q1'],
      captured_basin: [],
      self_sealing_detected: false,
      revocable_handoff: true,
    },
    taint: {
      var_taints: {
        yu_prose: {
          stratum,
          offers: stratum === 'S3' ? ['normative_offer'] : [],
          eff_vars: [],
          unmapped_yet: hasOpen,
          lean_anchors: [],
          source_span: text,
        },
      },
      step_stratum: stratum,
      has_unmapped_yet: hasOpen,
      overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
      lean_anchors: [],
    },
    boundary_and_monitor: {
      boundary_marker: '界外: 依然未知',
      unmapped_slots: unmapped,
      has_open_locus: hasOpen,
      epistemic_status: hasOpen ? '依然未知' : 'mapped',
      wall_tag: 'WALL_FIREWALL1_FINITE_PREFIX',
      attribution: 'ATTRIBUTION_CONSISTENT_NOT_ETERNAL',
      ville_crossed: false,
      crossing_step: null,
      wealth_rat: '1/1',
      offending_observable: null,
      ker_pi_model_collision: witnessed,
      equal_image_opposite_outcomes: null,
      stop_verbal_refinement: witnessed,
      widening_action: witnessed ? '拓界_INTERFACE_WIDENING' : 'NONE',
      widening_demand: null,
      added_observables: [],
    },
  };
  return validateAndNormalizeTraceEnvelope({
    schema: 'daoli-trace-v1',
    base_obs_schema: 'daoli-obs-v1',
    trace_id: `yu-op15-${Date.now()}`,
    source_mode: 'yu_op15',
    overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
    verdict: traceVerdict,
    stratum,
    lean_anchors: [],
    observable_object: {
      object_id: 'yu_fiber_chart_object',
      domain: 'chinese_semantic_unfolding',
      stratum,
      loci: [
        { locus_id: 'observer', kind: 'observer', attrs: { mode: 'op15' }, allowed_transitions: ['parse'], blocked_transitions: [], epistemic_stratum: 'S1', unmapped_yet: false, lean_anchors: [] },
        { locus_id: 'observed', kind: 'utterance', attrs: { text }, allowed_transitions: ['unfold'], blocked_transitions: [], epistemic_stratum: stratum, unmapped_yet: hasOpen, lean_anchors: [] },
      ],
      observation_family: [
        { obs_id: 'sppf_chart', observer_locus: 'observer', observed_locus: 'observed', projected_keys: ['fate', 'stratum'], quotient_map_id: 'op15_fiber', stratum, lean_anchors: [] },
      ],
      couplings: [
        { observer: 'observer', observed: 'observed', fiber_map: [['fate', fate]], disturbance: [], is_classical: true },
      ],
      support_channels: [
        { source_locus: 'observer', sink_locus: 'observed', channel: 'semantic_support', capacity: '1/1', initial_reserve: '1/1', floor: '1/4' },
      ],
      open_boundary_marker: '界外: 依然未知',
      unmapped_slots: unmapped,
      normative_offers: stratum === 'S3' ? [{ offer_id: 'yu_s3', stratum: 'S3', text, lean_anchors: [] }] : [],
      isolated_readings: stratum === 'U' ? [{ reading_id: 'yu_u', stratum: 'U', text, lean_anchors: [] }] : [],
    },
    steps: [stepEntry],
  });
}

export async function replayYuProseToTrace({ cggInvoke, verifyDcert = null, input }) {
  const { op: cggOp, payload } = selectCggOp(input);
  const text = payload?.text ?? (typeof input === 'string' ? input : '');
  const op15Res = await cggInvoke(cggOp, payload);
  if (cggOp === 15 && op15Res?.ok === false && op15Res?.error?.code === 'E-CGG-SYNTAX' && /Unknown op/i.test(String(op15Res?.error?.message ?? ''))) {
    return {
      ok: false,
      cgg_op: 15,
      mode: 'op15_capability_missing',
      op15_supported: false,
      verdict: 'OP15_NOT_IN_WASM_BINARY',
      text,
      message: 'Loaded daoli_cgg_wasm does not yet expose Op 15 (Track 2B Fiber-Chart SPPF).',
      overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
      input_snapshot: payload,
    };
  }
  const trace = buildTraceFromOp15Result(text, op15Res);
  const op14Bundle = buildOp14MultiStepBundle(trace);
  const op14Res = await cggInvoke(14, op14Bundle);
  let dcertReceipt = null;
  if (typeof verifyDcert === 'function') {
    const certRaw = op14Res?.dcert_bytes ?? op14Res?.certificate ?? op14Res?.dcert;
    const goalRaw = op14Res?.goal_dcert ?? op14Res?.goal;
    if (certRaw && goalRaw) {
      dcertReceipt = await verifyDcert(certRaw, goalRaw);
    } else if (op14Res?.kernel_verified !== undefined) {
      dcertReceipt = { ok: Boolean(op14Res.kernel_verified), sha256: op14Res.sha256 ?? null, code: op14Res.kernel_verified ? 'ACCEPTED' : (op14Res.status ?? 'SKIPPED') };
    }
  }
  trace.op14_multi_step_receipt = op14Res;
  trace.dcert_receipt = dcertReceipt;
  if (op14Res?.ok === false && trace.ok) {
    trace.ok = false;
    trace.verdict = 'OBSTRUCTED';
  }
  return {
    ...op15Res,
    mode: 'op15_trace_replay',
    op15_supported: true,
    cgg_op: cggOp,
    text,
    verdict: trace.verdict,
    overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
    kernel_verified: Boolean(dcertReceipt?.ok ?? op14Res?.kernel_verified),
    trace,
    op14_multi_step_receipt: op14Res,
    dcert_receipt: dcertReceipt,
    lean4: collectCggLean4(op14Res) ?? collectCggLean4(op15Res),
    input_snapshot: payload,
  };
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
    surfaces: { wen: '道', zh: '大化流行之关系展开', ascii: 'Dao.Core.Kernel.Unfolding' },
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
    surfaces: { wen: '当 (即 / 今 / 应)', zh: '当多纤 (当且仅当·当下·当…则…·既欲当·应当)', ascii: 'dang (iff / now / cond / fa / ought)' },
    kind: 'multi_fiber_operator',
    stratum: 'S3',
    const_ids: [131, 140, 149],
    band: 1,
    operator_kind: 'MULTI_FIBER_OPERATOR',
    wall3_combinator: 'K1.App | K4.ContextEq | K6b.OfferFW2',
    wall3_group: 'K_1 / K_4 / K_6b',
    forbid_lean_anchors: true,
    unmapped_yet: false,
    verification_grade: 'Std-3 Cited',
    splits: [
      { tag: '当@即', stratum: 'S1', combinator: 'K1.App (131)', gloss: '当且仅当 (S1 IFF ↔) · 当…则… (S1 COND) · 担当/稳当/恰当/适当/相当/当然 (S1 INTACT)' },
      { tag: '当@今', stratum: 'S1', combinator: 'K4.ContextEq (140)', gloss: '当下 / 当今 / 当时 / 当此 / 当际 (S1 TimeAtom.Jin)' },
      { tag: '当@应', stratum: 'S3', combinator: 'K6b.OfferFW2 (149)', gloss: '既欲V，当A (法 explicit-Val) vs. 无条件应当 (S3, lean_anchors forbidden)' },
    ],
    doc: 'Zero-lexical-ban multi-fiber operator: `当且仅当` (`S1` IFF), `当…则…` (`S1` COND), `当下/当今/当此/当际` (`S1` TimeAtom.Jin), `担当/稳当/恰当/适当/相当/当然` (`S1` INTACT), `既欲V，当A` (`法`), and `应当` (`S3`). Bare context-free `当` emits honest `OPEN_LOCUS` (`OPEN-LOCUS-MULTI-FIBER`, `NeedsGuidance`: `当@即 | 当@今 | 当@应`), never entering `DCERT`.',
    lean_snippet: '序;\n愿 shengsheng (id := 1) : "当@应 stays S3 without lean_anchors";\n律 dang_iff (P : 命) : P → P := 证 { 引 h; 确 h };',
    cgg_example: '甲开当且仅当乙闭。',
  },
  {
    id: 'core_glyph:当且仅当',
    glyph: '当且仅当',
    surfaces: { wen: '当且仅当', zh: '双向充要等价 (↔)', ascii: 'iff' },
    kind: 'rosetta_core_glyph',
    stratum: 'S1',
    const_ids: [131],
    band: 1,
    operator_kind: 'IFF',
    wall3_combinator: 'K1.App',
    wall3_group: 'K_1',
    forbid_lean_anchors: false,
    unmapped_yet: false,
    verification_grade: 'Dual-Checked',
    doc: 'Atomic `S1` biconditional `IFF` (`fate = INTACT`, `stratum = S1`). Never a lexical leak; Firewall 2 still blocks `S1 ↔ S3` smuggling (`律当且仅当义`).',
    lean_snippet: '序;\n律 dang_qie_jin_dang (P : 命) : P ↔ P := 证 { 分 { 引 h; 确 h } { 引 h; 确 h } };',
    cgg_example: '甲开当且仅当乙闭。',
  },
  {
    id: 'core_glyph:常',
    glyph: '常',
    surfaces: { wen: '常 (恒 / 频 / 纲)', zh: '常多纤 (常道·常见·常德)', ascii: 'chang (invariant / freq / precept)' },
    kind: 'multi_fiber_operator',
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
      { tag: '常道/常稳/常态/常规/恒常/常@恒', stratum: 'S1', combinator: 'K5.Gfp (145)', gloss: '恒常/跨全步不变 (S1 model invariant, time_atom: dao)' },
      { tag: '常见/常用/常有/经常/常常/常@频', stratum: 'S2', combinator: 'K6a.MonitorFW1 (148)', gloss: '有限窗频次经验规律 (S2 empirical frequency, time_atom: ji)' },
      { tag: '常德/五常/常@纲', stratum: 'S3', combinator: 'K6b.OfferFW2 (149)', gloss: '伦理常纲 (S3 normative precept, time_atom: wei, lean_anchors forbidden)' },
    ],
    doc: 'Multi-fiber operator separating `S1` invariants (`常道/常稳/常态/常规/恒常/常@恒`, `K5.Gfp`), `S2` finite empirical frequency (`常见/常用/常有/经常/常常/常@频`, `K6a.MonitorFW1`, `验 ⊭`), and `S3` normative precepts (`常德/五常/常@纲`, `K6b.OfferFW2`, `独 ⊭`). Bare context-free `常` emits `OPEN_LOCUS` (`OPEN-LOCUS-MULTI-FIBER`, `NeedsGuidance`: `常@恒 | 常@频 | 常@纲`).',
    lean_snippet: '序;\n律 chang_heng (P : 命) : P → P := 证 { 引 h; 确 h };',
    cgg_example: '常道稳。',
  },
  {
    id: 'core_glyph:欲',
    glyph: '欲',
    surfaces: { wen: '欲 (甲欲X / 欲坠 / 既欲 / 欲)', zh: '欲多纤 (主体偏好·将然·法前件·S3欲求)', ascii: 'yu (agent_val / prospective / fa_premise / normative)' },
    kind: 'multi_fiber_operator',
    stratum: 'S3',
    const_ids: [131, 149],
    band: 1,
    operator_kind: 'MULTI_FIBER_OPERATOR',
    wall3_combinator: 'K1.App | K6b.OfferFW2',
    wall3_group: 'K_1 / K_6b',
    forbid_lean_anchors: true,
    unmapped_yet: false,
    verification_grade: 'Std-3 Cited',
    splits: [
      { tag: '甲欲X', stratum: 'S1', combinator: 'K1.App (131)', gloss: '主体偏好 Val (S1 dynamical preference)' },
      { tag: '欲坠/欲断/欲来', stratum: 'S1', combinator: 'K1.App (131)', gloss: '将然趋势 (S1 prospective)' },
      { tag: '既欲X，则…', stratum: 'S1', combinator: 'K1.App (131)', gloss: '法显式Val前件 (licenses 宜/勿/当/应 conditional strategies)' },
      { tag: '欲 (unconditioned)', stratum: 'S3', combinator: 'K6b.OfferFW2 (149)', gloss: '无条件规范欲求 (S3, lean_anchors forbidden)' },
    ],
    doc: 'Multi-fiber operator: `甲欲X` (`S1` dynamical agent Val), `欲坠/欲断/欲来` (`S1` prospective), `既欲X，则…` (`法` explicit-Val premise), and unconditioned `欲` (`S3`, blocked from `S1 -> S3` smuggling).',
    lean_snippet: '// 甲欲X & 既欲V，宜A勿B resolve at S1/法; unconditioned 欲 stays S3.',
    cgg_example: '既欲不坠，则宜抓古松，勿抓飞鸟。',
  },
  {
    id: 'core_glyph:敢',
    glyph: '敢',
    surfaces: { wen: '敢 (知危而敢行 / 敢)', zh: '敢多纤 (越阈敢行·S3)', ascii: 'gan (risk_threshold / normative)' },
    kind: 'multi_fiber_operator',
    stratum: 'S3',
    const_ids: [131, 149],
    band: 1,
    operator_kind: 'MULTI_FIBER_OPERATOR',
    wall3_combinator: 'K1.App | K6b.OfferFW2',
    wall3_group: 'K_1 / K_6b',
    forbid_lean_anchors: true,
    unmapped_yet: false,
    verification_grade: 'Std-3 Cited',
    doc: 'Multi-fiber operator: `甲敢行` / `知危而敢行` (`S1` risk-threshold action) vs. unconditioned normative `敢` (`S3`, lean_anchors forbidden).',
    lean_snippet: '// 知危而敢行 resolves at S1; unconditioned 敢 stays S3.',
    cgg_example: '知危而敢行。',
  },
  {
    id: 'core_glyph:应',
    glyph: '应',
    surfaces: { wen: '应 (相应 / 既欲应 / 应当)', zh: '应多纤 (因果响应·法条件·应当)', ascii: 'ying (response / fa_policy / ought)' },
    kind: 'multi_fiber_operator',
    stratum: 'S3',
    const_ids: [131, 149],
    band: 1,
    operator_kind: 'MULTI_FIBER_OPERATOR',
    wall3_combinator: 'K1.App | K6b.OfferFW2',
    wall3_group: 'K_1 / K_6b',
    forbid_lean_anchors: true,
    unmapped_yet: false,
    verification_grade: 'Std-3 Cited',
    doc: 'Multi-fiber operator: `相应/应对/反应/感应/适应/应之` (`S1` causal response), `既欲X，应Y` (`法` conditional), vs. unconditioned `应当/应该/应` (`S3`, lean_anchors forbidden).',
    lean_snippet: '// 因果相应 resolves at S1; 应当/应 stays S3.',
    cgg_example: '因果相应。',
  },
  {
    id: 'core_glyph:宜',
    glyph: '宜',
    surfaces: { wen: '宜 (器宜其境 / 既欲宜 / 宜)', zh: '宜多纤 (结构适配·法推荐·S3)', ascii: 'yi (structural_fit / fa_rec / fitting)' },
    kind: 'multi_fiber_operator',
    stratum: 'S3',
    const_ids: [131, 149],
    band: 1,
    operator_kind: 'MULTI_FIBER_OPERATOR',
    wall3_combinator: 'K1.App | K6b.OfferFW2',
    wall3_group: 'K_1 / K_6b',
    forbid_lean_anchors: true,
    unmapped_yet: false,
    verification_grade: 'Std-3 Cited',
    doc: 'Multi-fiber operator: `相宜/器宜其境/适宜` (`S1` structural fit), `既欲X，宜Y` (`法` conditional), vs. unconditioned `宜` (`S3`, lean_anchors forbidden).',
    lean_snippet: '// 器宜其境 resolves at S1; unconditioned 宜 stays S3.',
    cgg_example: '器宜其境。',
  },
  {
    id: 'core_glyph:勿',
    glyph: '勿',
    surfaces: { wen: '勿 (既欲勿 / 勿)', zh: '勿多纤 (法条件禁止·S3)', ascii: 'wu (fa_forbid / normative_forbid)' },
    kind: 'multi_fiber_operator',
    stratum: 'S3',
    const_ids: [131, 149],
    band: 1,
    operator_kind: 'MULTI_FIBER_OPERATOR',
    wall3_combinator: 'K1.App | K6b.OfferFW2',
    wall3_group: 'K_1 / K_6b',
    forbid_lean_anchors: true,
    unmapped_yet: false,
    verification_grade: 'Std-3 Cited',
    doc: 'Multi-fiber operator: `既欲X，勿Y` (`法` conditional prohibition given explicit Val) vs. unconditioned `勿` (`S3`, lean_anchors forbidden).',
    lean_snippet: '// 既欲V，勿B resolves in 法; unconditioned 勿 stays S3.',
    cgg_example: '既欲不坠，则宜抓古松，勿抓飞鸟。',
  },
  {
    id: 'core_glyph:莫',
    glyph: '莫',
    surfaces: { wen: '莫 (莫不 / 莫能 / 莫非)', zh: '全称否定 (K1.NoExists)', ascii: 'mo (no_exists)' },
    kind: 'rosetta_core_glyph',
    stratum: 'S1',
    const_ids: [131],
    band: 1,
    operator_kind: 'NEG / QUANT',
    wall3_combinator: 'K1.App / K1.Pi',
    wall3_group: 'K_1',
    forbid_lean_anchors: false,
    unmapped_yet: false,
    verification_grade: 'Dual-Checked',
    doc: 'Classical `S1` universal negation (`K1.NoExists`: ¬∃, `莫不/莫能/莫非`); liberated from `banned_nicknames`.',
    lean_snippet: '// 莫不 / 莫能 / 莫非 -> S1 K1.NoExists',
    cgg_example: '莫不观之。',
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

function joinFiberModes(aKind, aLevel, bKind, bLevel) {
  if (aKind === 'du' || bKind === 'du') return { kind: 'du', level: 0 };
  if (aKind === 'yuan' || bKind === 'yuan') return { kind: 'yuan', level: 0 };
  if (aKind === 'yan' || bKind === 'yan') return { kind: 'yan', level: 0 };
  return { kind: 'li', level: Math.max(Number(aLevel ?? 0), Number(bLevel ?? 0)) };
}

function stratumToFiberMode(stratum) {
  if (stratum === 'S3') return { kind: 'yuan', level: 0 };
  if (stratum === 'U') return { kind: 'du', level: 0 };
  if (stratum === 'S2') return { kind: 'yan', level: 0 };
  return { kind: 'li', level: 0 };
}

function buildUnifiedFiberIrUnit(slotRes, abduceRes) {
  const slotMode = slotRes?.fiber_ir?.mode ?? { kind: 'li', level: 0 };
  const abduceMode = abduceRes?.mode ?? { base: 'li', level: 0 };
  let mode = joinFiberModes(slotMode.kind ?? 'li', slotMode.level ?? 0, abduceMode.base ?? 'li', abduceMode.level ?? 0);
  if (abduceRes?.fw1_finite_eternal_blocked) {
    mode = joinFiberModes(mode.kind, mode.level, 'yan', 0);
  }

  const unmappedSet = new Set();
  for (const u of slotRes?.unmapped_loci ?? []) {
    if (String(u).includes('如')) unmappedSet.add('如');
  }
  for (const u of abduceRes?.unmapped_yet ?? []) {
    if (u) unmappedSet.add(String(u));
  }
  const unmappedTokens = Array.from(unmappedSet);

  const debtsBySlot = new Map();
  const addDebt = (slot, kind, stratum, constraint) => {
    if (!debtsBySlot.has(slot)) {
      debtsBySlot.set(slot, {
        slot: String(slot),
        kind: String(kind),
        ty_expr: '命',
        mode: stratumToFiberMode(stratum),
        depends_on: [],
        requires_probe: true,
        auto_pi_close: false,
        resolved_by: null,
        constraint: String(constraint ?? ''),
      });
    }
  };

  if (unmappedSet.has('如')) {
    addDebt('?op_如', 'unmapped_yet', 'S2', 'Rule 2: `如` 保持为依然未知 (?op_如)');
  }
  for (const d of abduceRes?.open_debts ?? []) {
    let dk = String(d?.kind ?? 'missing_premise');
    const slot = String(d?.slot ?? '?debt');
    if (dk === 'unmappedYet' || slot === '?op_如') dk = 'unmapped_yet';
    else if (dk === 'finitePrefix') dk = 'fw1_finite_log_boundary';
    else if (dk === 'normativeOffer') dk = 'normative_boundary';
    else if (dk === 'readingGloss') dk = 'isolated_reading';
    addDebt(slot, dk, String(d?.stratum ?? 'S1'), d?.prompt ?? '');
  }
  const blockers = new Set(Array.isArray(abduceRes?.mode?.seal_blockers) ? abduceRes.mode.seal_blockers : []);
  if (blockers.has('negated_clause_blocks_positive_seal')) {
    addDebt('?negated_positive_seal_blocked', 'negated_s1_anchor', 'S1', '否定子句阻断正向 S1 封存');
  }
  if (blockers.has('missing_predicate_or_relation')) {
    addDebt('?pred_missing', 'missing_premise', 'S1', '仅有载体而缺少谓词/关系见证，不能封存为定 (DingV)');
  }
  if (abduceRes?.fw1_finite_eternal_blocked) {
    addDebt('?fw1_finite_to_eternal', 'fw1_finite_log_boundary', 'S2', '验 ⊭ (FW1): NEVER_CERTIFIED_BY_FINITE_LOGS');
  }

  const metaForks = [];
  for (const mf of slotRes?.meta_forks ?? []) {
    const s = typeof mf === 'string' ? mf : (mf?.locus ?? mf?.glyph ?? '');
    if (s && !metaForks.includes(s)) metaForks.push(s);
  }
  for (const mf of abduceRes?.meta_forks ?? []) {
    if (mf && mf.pruned_to == null && mf.locus && !metaForks.includes(mf.locus)) {
      metaForks.push(String(mf.locus));
    }
  }

  const retiredSteps = (abduceRes?.retired_steps ?? []).map((rs) => ({
    predicate: `${rs?.entity ?? ''}.${rs?.retired_prop ?? ''}`,
    step_label: String(rs?.trigger ?? ''),
    footprint: Array.isArray(rs?.footprint) ? rs.footprint.map(String) : [],
  }));

  const debts = Array.from(debtsBySlot.values());
  const conflicts = Array.isArray(abduceRes?.conflicts) ? abduceRes.conflicts : [];
  const abKind = String(abduceRes?.verdict?.kind ?? 'QueV');
  let fiberKind = 'QueV';
  if (conflicts.length > 0 || abKind === 'FalseV') fiberKind = 'FalseV';
  else if (abKind === 'EmptyV') fiberKind = 'EmptyV';
  else if (debts.length === 0 && metaForks.length === 0 && unmappedTokens.length === 0 && retiredSteps.length === 0 && abKind === 'DingV') {
    fiberKind = 'DingV';
  }
  const epistemic = fiberKind === 'DingV' || fiberKind === 'FalseV' ? '定' : '缺';
  const hasS2 = mode.kind === 'yan' || Boolean(abduceRes?.mode_split?.yan_s2?.length);

  return {
    schema: 'wenli-fiber-ir-v1',
    unit_id: 'wenli_unified_pipeline',
    mode,
    mode_stratum: mode.kind === 'du' ? 'U' : (mode.kind === 'yuan' ? 'S3' : (mode.kind === 'yan' ? 'S2' : 'S1')),
    epistemic,
    fiber_kind: fiberKind,
    quote_level: mode.kind === 'li' && mode.level >= 1 ? 0 : null,
    ambient_level: mode.kind === 'li' ? mode.level : 0,
    unmapped_tokens: unmappedTokens,
    lue_guards: [],
    retired_steps: retiredSteps,
    debts,
    meta_forks: metaForks,
    has_s2_provenance: hasS2,
    auto_pi_close: false,
    formal_s1_schema: null,
  };
}

export async function createHandler(readBytes = null, options = {}) {
  const readRawDistBytes = async (distName) => {
    if (readBytes) return await readBytes(distName);
    const resp = await fetch(new URL(`./dist/${distName}.wasm`, import.meta.url));
    if (!resp.ok) {
      throw new Error(`Missing ${distName}.wasm (HTTP ${resp.status})`);
    }
    return new Uint8Array(await resp.arrayBuffer());
  };
  const loadModule = readBytes
    ? async ({ module }) => {
        const distName = DIST_MODULE_NAME[module] ?? module;
        const bytes = await readBytes(distName);
        return {
          bytes,
          cacheKey: `custom:${distName}`,
          strictExports: distName !== 'wen-stage2' && distName !== 'wen-kernel' && distName !== 'wen-sitop',
        };
      }
    : async ({ module }) => {
        const distName = DIST_MODULE_NAME[module] ?? module;
        const bytes = await readRawDistBytes(distName);
        return {
          bytes,
          cacheKey: `fetch:${distName}`,
          strictExports: distName !== 'wen-stage2' && distName !== 'wen-kernel' && distName !== 'wen-sitop',
        };
      };

  const host = createDaoliHost({ loadModule });
  const getModuleInvoker = async (name) => {
    const entry = await host.getInvoker({ module: name });
    return (op, input) => entry.invoke(op, input);
  };
  const tryGetModuleInvoker = async (name) => {
    try {
      return await getModuleInvoker(name);
    } catch {
      return null;
    }
  };
  const readDistBytesOptional = async (name) => {
    try {
      const distName = DIST_MODULE_NAME[name] ?? name;
      return await readRawDistBytes(distName);
    } catch {
      return null;
    }
  };

  // Pre-load core, kernel, and stage0 at startup for backwards compatibility with v1.
  const [core, kernel, stage0] = await Promise.all(['core', 'kernel', 'stage0'].map(getModuleInvoker));
  let wenKernel;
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
  async function getWenKernel() { return (wenKernel ??= await getModuleInvoker('wen-kernel')); }
  async function getElab() { return (elab ??= await getModuleInvoker('elab')); }
  async function getSmt() { return (smt ??= await getModuleInvoker('smt')); }
  async function getCgg() { return (cgg ??= await getModuleInvoker('cgg')); }

  const json = (f, op, v) => JSON.parse(decoder.decode(f(op, v)));

  function parseKernelReply(rawBytes) {
    const text = decoder.decode(rawBytes);
    if (text === 'E-LIMIT:MEMORY_BUDGET') {
      return {
        ok: false,
        code: 'E-LIMIT:MEMORY_BUDGET',
        detail: 'Static 128 MiB heap budget exceeded',
      };
    }
    try {
      return JSON.parse(text);
    } catch {
      return { ok: false, code: 'E-KERNEL-INVALID-REPLY', detail: text.slice(0, 200) };
    }
  }

  function sha256WithKernel(bytes) {
    return decoder.decode(kernel(3, bytes));
  }

  function formatMirrorVerdict(kernelId, label, rawRes) {
    const ok = Boolean(rawRes?.ok);
    const code = ok ? 'ACCEPTED' : (rawRes?.code ?? 'REJECTED');
    return {
      kernel: kernelId,
      label,
      ok,
      verdict: code,
      code,
      detail: rawRes?.detail ?? null,
      root_id: rawRes?.root_id ?? null,
      stratum: rawRes?.stratum ?? null,
      sha256: rawRes?.sha256 ?? null,
      steps: rawRes?.steps ?? null,
      level_branches: rawRes?.level_branches ?? null,
      traversals: rawRes?.traversals ?? null,
      alloc_bytes: rawRes?.alloc_bytes ?? null,
      arena_used: rawRes?.arena_used ?? null,
    };
  }

  function buildPacketOp1(certBytes, goalBytes) {
    const b = new Uint8Array(24 + certBytes.length + goalBytes.length);
    const dv = new DataView(b.buffer);
    dv.setUint32(16, certBytes.length, true);
    b.set(certBytes, 20);
    dv.setUint32(20 + certBytes.length, goalBytes.length, true);
    b.set(goalBytes, 24 + certBytes.length);
    return b;
  }

  function buildPacketOp5(certBytes, goalBytes, budgets = {}, ceilings = {}) {
    const frame = new Uint8Array(28 + certBytes.length + goalBytes.length);
    const dv = new DataView(frame.buffer);
    const applied = writeBudgetHeader5(dv, 0, budgets, ceilings);
    dv.setUint32(20, certBytes.length, true);
    frame.set(certBytes, 24);
    dv.setUint32(24 + certBytes.length, goalBytes.length, true);
    frame.set(goalBytes, 28 + certBytes.length);
    return { frame, applied };
  }

  async function verifyDualMirror(certificate, goal, budgets = null) {
    const certBytes = certificate instanceof Uint8Array ? certificate : new Uint8Array(certificate);
    const goalBytes = goal instanceof Uint8Array ? goal : new Uint8Array(goal);
    const dcertSha256 = sha256WithKernel(certBytes);

    let rustRaw;
    let applied = null;
    let info = null;
    if (budgets !== null) {
      info = getKernelInfo();
      const pkt = buildPacketOp5(certBytes, goalBytes, budgets, info.ceilings ?? {});
      applied = pkt.applied;
      rustRaw = parseKernelReply(kernel(5, pkt.frame));
    } else {
      rustRaw = parseKernelReply(kernel(1, buildPacketOp1(certBytes, goalBytes)));
    }

    let wenRaw;
    try {
      const wenMod = await getWenKernel();
      if (budgets !== null) {
        const pkt = buildPacketOp5(certBytes, goalBytes, budgets, info?.ceilings ?? {});
        wenRaw = parseKernelReply(wenMod(5, pkt.frame));
      } else {
        wenRaw = parseKernelReply(wenMod(1, buildPacketOp1(certBytes, goalBytes)));
      }
    } catch (err) {
      wenRaw = {
        ok: false,
        code: 'E-WEN-KERNEL-UNAVAILABLE',
        detail: String(err?.message ?? err),
      };
    }

    const rustVerdict = formatMirrorVerdict('daoli_kernel_wasm', 'Frozen Rust v1.1', rustRaw);
    const wenVerdict = formatMirrorVerdict('wen-kernel', 'Self-hosted Classical Wen', wenRaw);

    let agree = false;
    if (rustVerdict.ok && wenVerdict.ok) {
      agree =
        rustVerdict.root_id === wenVerdict.root_id &&
        rustVerdict.sha256 === wenVerdict.sha256 &&
        rustVerdict.stratum === wenVerdict.stratum;
    } else if (!rustVerdict.ok && !wenVerdict.ok) {
      agree = rustVerdict.code === wenVerdict.code;
    }

    const hitMemBudget =
      rustVerdict.code === 'E-LIMIT:MEMORY_BUDGET' ||
      wenVerdict.code === 'E-LIMIT:MEMORY_BUDGET';
    const budgetNote = hitMemBudget
      ? 'E-LIMIT:MEMORY_BUDGET: certificate exceeded the kernel 128 MiB / alloc budget on this input; split into smaller modules or verify via host Lean 4.'
      : null;

    return {
      rustRaw,
      wenRaw,
      rust_verdict: rustVerdict,
      wen_verdict: wenVerdict,
      agree,
      dcert_sha256: dcertSha256,
      dcert_bytes: certBytes.length,
      dcert_hex_preview: formatHexPreview(certBytes),
      budget_note: budgetNote,
      info,
      applied,
    };
  }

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
  // DCERT); BOTH frozen daoli-kernel v1.1 and self-hosted wen-kernel then replay the entry DCERT.
  async function elabModuleGraph(elabMod, envelope, tamperMode = 'none') {
    const graphReq = { entry: envelope.entry, modules: envelope.modules };
    if (envelope.cache) graphReq.cache = envelope.cache;
    if (envelope.guitu) graphReq.guitu = envelope.guitu;
    const elabRes = json(elabMod, 1, { ...graphReq, export_lean4: envelope.export_lean4 ?? true });
    if (!elabRes.ok) {
      return {
        ok: false,
        verdict: elabRes.code ?? elabRes.verdict ?? 'E-ELAB-REJECTED',
        entry: envelope.entry,
        goal_origin: elabRes.goal_origin ?? null,
        elab: elabRes,
        kernel: null,
        wen_kernel: null,
        rust_verdict: null,
        wen_verdict: null,
        agree: null,
        dcert_sha256: null,
        dcert_bytes: 0,
        overall_certification: HONEST_BOUNDARIES.overall_certification,
        boundaries: { ...HONEST_BOUNDARIES },
      };
    }
    const rawCertBytes = elabMod(2, graphReq);
    const rawGoalBytes = new Uint8Array(elabRes.goal_dcert ?? []);
    const tam = applyDcertTamper(rawCertBytes, rawGoalBytes, tamperMode, sha256WithKernel);
    const hasBytes = isDcertBytes(tam.certBytes) && tam.goalBytes.length > 0;
    const mirror = hasBytes
      ? await verifyDualMirror(tam.certBytes, tam.goalBytes, tamperMode === 'budget' ? { max_alloc_bytes: 16 } : null)
      : {
          rustRaw: { ok: false, code: 'E-MISSING-DCERT' },
          wenRaw: { ok: false, code: 'E-MISSING-DCERT' },
          rust_verdict: formatMirrorVerdict('daoli_kernel_wasm', 'Frozen Rust v1.1', { ok: false, code: 'E-MISSING-DCERT' }),
          wen_verdict: formatMirrorVerdict('wen-kernel', 'Self-hosted Classical Wen', { ok: false, code: 'E-MISSING-DCERT' }),
          agree: null, // Neither kernel ran.
          dcert_sha256: sha256WithKernel(tam.certBytes),
          dcert_bytes: tam.certBytes.length,
          dcert_hex_preview: formatHexPreview(tam.certBytes),
          budget_note: null,
        };
    const dualOk = Boolean(elabRes.ok && mirror.rustRaw.ok && mirror.wenRaw.ok && mirror.agree);
    const modules = (elabRes.modules ?? []).map(({ dcert, ...rest }) => ({ ...rest, dcert_bytes: Array.isArray(dcert) ? dcert.length : 0 }));
    const cache = Object.fromEntries((elabRes.modules ?? [])
      .filter((m) => Array.isArray(m.dcert) && m.digest && m.sha256)
      .map((m) => [m.name, { digest: m.digest, sha256: m.sha256, dcert: m.dcert }]));
    const verdict = dualOk
      ? 'PROVED_DUAL_REFEREE_OK'
      : (mirror.agree === false ? 'E-DUAL-MIRROR-MISMATCH' : (mirror.rustRaw.code ?? mirror.wenRaw.code ?? 'KERNEL_REJECTED'));
    return {
      ok: dualOk,
      verdict,
      referee_scope: 'independent_dual_mirror_dcert_check_against_elaborated_goal',
      elab_verdict: elabRes.verdict,
      entry: elabRes.entry ?? envelope.entry,
      module_order: elabRes.order ?? [],
      modules,
      goal_origin: elabRes.goal_origin ?? null,
      root_name: elabRes.root_name ?? null,
      dcert_bytes: mirror.dcert_bytes,
      dcert_sha256: mirror.dcert_sha256,
      dcert_hex_preview: mirror.dcert_hex_preview,
      tamper_applied: tam.tamper_applied,
      tamper_detail: tam.tamper_detail,
      rust_verdict: mirror.rust_verdict,
      wen_verdict: mirror.wen_verdict,
      agree: mirror.agree,
      kernel: mirror.rustRaw,
      wen_kernel: mirror.wenRaw,
      certificate: [...tam.certBytes],
      goal: [...tam.goalBytes],
      cache,
      lean4: elabRes.lean4 ?? null,
      ...(typeof elabRes.core7_asm === 'string' ? { core7_asm: elabRes.core7_asm } : {}),
      overall_certification: HONEST_BOUNDARIES.overall_certification,
      boundaries: {
        ...HONEST_BOUNDARIES,
        ...(mirror.budget_note ? { budget_note: mirror.budget_note } : {}),
      },
      ...(mirror.budget_note ? { budget_note: mirror.budget_note } : {}),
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
    tamper = 'none',
    context = '',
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
        const rawCert = parseBinaryInput(req.dcert ?? req.certificate ?? req.dcert_hex ?? req.dcert_b64, 'dcert');
        const rawGoal = parseBinaryInput(req.goal ?? req.goal_dcert ?? req.goal_hex ?? req.goal_b64, 'goal');
        const tamperMode = req.tamper ?? tamper ?? 'none';
        const tam = applyDcertTamper(rawCert, rawGoal, tamperMode, sha256WithKernel);
        const budgets = tamperMode === 'budget' ? { max_alloc_bytes: 16, ...(req.budgets ?? {}) } : (req.budgets ?? {});
        const mirror = await verifyDualMirror(tam.certBytes, tam.goalBytes, budgets);
        const verifyRes = mirror.rustRaw;
        const dualOk = Boolean(verifyRes.ok && mirror.wenRaw.ok && mirror.agree);
        let exportRes = null;
        if (req.export_lean4) {
          exportRes = runDcertOp6(tam.certBytes, budgets).exportRes;
        }
        const verdict = dualOk
          ? 'ACCEPTED'
          : (mirror.agree === false ? 'E-DUAL-MIRROR-MISMATCH' : (verifyRes.code ?? mirror.wenRaw.code ?? 'REJECTED'));
        return {
          ok: dualOk,
          mode: 'dcert',
          verdict,
          kernel: verifyRes,
          wen_kernel: mirror.wenRaw,
          rust_verdict: mirror.rust_verdict,
          wen_verdict: mirror.wen_verdict,
          agree: mirror.agree,
          dcert_bytes: tam.certBytes.length,
          dcert_sha256: mirror.dcert_sha256,
          dcert_hex_preview: mirror.dcert_hex_preview,
          goal_bytes: tam.goalBytes.length,
          tamper_applied: tam.tamper_applied,
          tamper_detail: tam.tamper_detail,
          budgets_applied: mirror.applied,
          kernel_ceilings: mirror.info?.ceilings ?? null,
          kernel_defaults: mirror.info?.defaults ?? null,
          fw2_clean_s1: Boolean(dualOk && verifyRes.stratum === 'S1'),
          certificate: [...tam.certBytes],
          goal: [...tam.goalBytes],
          lean4: exportRes?.ok ? exportRes.lean4 : null,
          lean4_export: exportRes,
          overall_certification: HONEST_BOUNDARIES.overall_certification,
          boundaries: {
            ...HONEST_BOUNDARIES,
            ...(mirror.budget_note ? { budget_note: mirror.budget_note } : {}),
          },
          ...(mirror.budget_note ? { budget_note: mirror.budget_note } : {}),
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
      case 'trace':
      case 'guard': {
        const rawText = typeof input === 'string' ? input : null;
        if (rawText && hasJsonFloatLiteral(rawText)) {
          return {
            ok: false,
            mode: 'guard',
            verdict: 'COMPILE_ERROR:FLOAT_FORBIDDEN',
            stratum: 'S2',
            overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
            error: { code: 'COMPILE_ERROR:FLOAT_FORBIDDEN', message: 'Floating-point numbers are forbidden in daoli-obs-v1 / daoli-trace-v1 envelopes; use integers or exact "p/q" strings.' },
          };
        }
        const env = rawText ? JSON.parse(rawText) : input;
        if (!env || typeof env !== 'object' || Array.isArray(env)) {
          throw new Error('Alignment Guard envelope must be a JSON object');
        }
        const schemaVersion = env.schema_version ?? env.schema ?? env.kind ?? 'daoli-obs-v1';
        if (schemaVersion === 'daoli-trace-v1' || env.schema === 'daoli-trace-v1' || tab === 'trace') {
          const normTrace = validateAndNormalizeTraceEnvelope(env);
          if (!normTrace.ok && (normTrace.verdict === 'COMPILE_ERROR:FLOAT_FORBIDDEN' || normTrace.verdict === 'E-FW1-ETERNAL-PROMOTION' || normTrace.verdict === 'REJECTED_FW2' || normTrace.verdict === 'E-TRACE-RATIONAL' || normTrace.verdict === 'REJECTED_RESERVE_DEPLETED')) {
            return normTrace;
          }
          const wasmMode = env.wasm_check ?? 'auto';
          let wasmCheck = null;
          let op14Receipt = normTrace.op14_multi_step_receipt ?? null;
          let dcertReceipt = normTrace.dcert_receipt ?? null;
          if (wasmMode !== 'none') {
            if (wasmMode === 'core_op3') {
              const res = json(core, 3, env.audit ?? env);
              wasmCheck = { engine: 'daoli_core_wasm', op: 3, executed: true, result: res };
            } else if (wasmMode === 'core_op4') {
              const res = json(core, 4, env.monitor ?? env);
              wasmCheck = { engine: 'daoli_core_wasm', op: 4, executed: true, result: res };
            } else {
              const cggMod = await getCgg();
              const op14Bundle = buildOp14MultiStepBundle(normTrace);
              const res = json(cggMod, 14, op14Bundle);
              op14Receipt = res;
              wasmCheck = { engine: 'daoli_cgg_wasm', op: 14, executed: true, result: res };
              const certRaw = res?.dcert_bytes ?? res?.certificate ?? res?.dcert;
              const goalRaw = res?.goal_dcert ?? res?.goal;
              if (certRaw && goalRaw) {
                dcertReceipt = verify(parseBinaryInput(certRaw), parseBinaryInput(goalRaw));
              } else if (res?.kernel_verified !== undefined) {
                dcertReceipt = { ok: Boolean(res.kernel_verified), sha256: res.sha256 ?? null, code: res.kernel_verified ? 'ACCEPTED' : (res.status ?? 'REJECTED') };
              }
            }
          }
          const lean4 = collectCggLean4(op14Receipt) ?? normTrace.lean4 ?? null;
          return {
            ...normTrace,
            mode: 'guard',
            trace_mode: true,
            schema_version: 'daoli-trace-v1',
            op14_multi_step_receipt: op14Receipt,
            dcert_receipt: dcertReceipt,
            wasm_check: wasmCheck,
            ...(lean4 ? { lean4 } : {}),
            input_snapshot: env,
          };
        }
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
        const reqTamper = (input && typeof input === 'object' && !Array.isArray(input) && typeof input.tamper === 'string')
          ? input.tamper
          : tamper;
        const envelope = moduleEnvelope(input);
        if (envelope) return elabModuleGraph(elabMod, envelope, reqTamper);
        const source = typeof input === 'string' ? input : String(input?.source ?? '');
        let elabRes;
        try {
          elabRes = json(elabMod, 1, { source, export_lean4: true });
        } catch (err) {
          const msg = String(err?.message ?? err);
          const isBudget = /memory|unreachable|oob|arena|budget/i.test(msg);
          const budgetNote = isBudget
            ? 'E-LIMIT:MEMORY_BUDGET: elaboration exceeded the 128 MiB WASM RequestArena on this input; split into smaller modules or verify via host Lean 4.'
            : null;
          return {
            ok: false,
            verdict: isBudget ? 'E-LIMIT:MEMORY_BUDGET' : 'E-ELAB-TRAP',
            elab: { ok: false, code: isBudget ? 'E-LIMIT:MEMORY_BUDGET' : 'E-ELAB-TRAP', message: msg },
            kernel: null,
            wen_kernel: null,
            rust_verdict: null,
            wen_verdict: null,
            agree: null,
            goal_origin: null,
            dcert_sha256: null,
            dcert_bytes: 0,
            overall_certification: HONEST_BOUNDARIES.overall_certification,
            boundaries: {
              ...HONEST_BOUNDARIES,
              ...(budgetNote ? { budget_note: budgetNote } : {}),
            },
            ...(budgetNote ? { budget_note: budgetNote } : {}),
          };
        }
        if (!elabRes.ok) {
          const elabCode = elabRes.code ?? elabRes.verdict ?? 'E-ELAB-REJECTED';
          const budgetNote = elabCode === 'E-LIMIT:MEMORY_BUDGET'
            ? 'E-LIMIT:MEMORY_BUDGET: elaboration exceeded memory budget on this input.'
            : null;
          return {
            ok: false,
            verdict: elabCode,
            elab: elabRes,
            kernel: null,
            wen_kernel: null,
            rust_verdict: null,
            wen_verdict: null,
            agree: null,
            goal_origin: elabRes.goal_origin ?? null,
            dcert_sha256: null,
            dcert_bytes: 0,
            overall_certification: HONEST_BOUNDARIES.overall_certification,
            boundaries: {
              ...HONEST_BOUNDARIES,
              ...(budgetNote ? { budget_note: budgetNote } : {}),
            },
            ...(budgetNote ? { budget_note: budgetNote } : {}),
          };
        }
        const rawCertBytes = elabMod(2, { source });
        const rawGoalBytes = new Uint8Array(elabRes.goal_dcert ?? []);
        const tam = applyDcertTamper(rawCertBytes, rawGoalBytes, reqTamper, sha256WithKernel);
        const hasBytes = isDcertBytes(tam.certBytes) && tam.goalBytes.length > 0;
        const mirror = hasBytes
          ? await verifyDualMirror(tam.certBytes, tam.goalBytes, reqTamper === 'budget' ? { max_alloc_bytes: 16 } : null)
          : {
              rustRaw: { ok: false, code: 'E-MISSING-DCERT' },
              wenRaw: { ok: false, code: 'E-MISSING-DCERT' },
              rust_verdict: formatMirrorVerdict('daoli_kernel_wasm', 'Frozen Rust v1.1', { ok: false, code: 'E-MISSING-DCERT' }),
              wen_verdict: formatMirrorVerdict('wen-kernel', 'Self-hosted Classical Wen', { ok: false, code: 'E-MISSING-DCERT' }),
              agree: null, // Neither kernel ran.
              dcert_sha256: sha256WithKernel(tam.certBytes),
              dcert_bytes: tam.certBytes.length,
              dcert_hex_preview: formatHexPreview(tam.certBytes),
              budget_note: null,
            };
        const dualOk = Boolean(elabRes.ok && mirror.rustRaw.ok && mirror.wenRaw.ok && mirror.agree);
        const verdict = dualOk
          ? 'PROVED_DUAL_REFEREE_OK'
          : (mirror.agree === false ? 'E-DUAL-MIRROR-MISMATCH' : (mirror.rustRaw.code ?? mirror.wenRaw.code ?? 'KERNEL_REJECTED'));
        return {
          ok: dualOk,
          verdict,
          referee_scope: 'independent_dual_mirror_dcert_check_against_elaborated_goal',
          elab_verdict: elabRes.verdict,
          goal_origin: elabRes.goal_origin ?? null,
          root_name: elabRes.root_name ?? null,
          dcert_bytes: mirror.dcert_bytes,
          dcert_sha256: mirror.dcert_sha256,
          dcert_hex_preview: mirror.dcert_hex_preview,
          tamper_applied: tam.tamper_applied,
          tamper_detail: tam.tamper_detail,
          rust_verdict: mirror.rust_verdict,
          wen_verdict: mirror.wen_verdict,
          agree: mirror.agree,
          kernel: mirror.rustRaw,
          wen_kernel: mirror.wenRaw,
          certificate: [...tam.certBytes],
          goal: [...tam.goalBytes],
          lean4: elabRes.lean4 ?? null,
          ...(typeof elabRes.core7_asm === 'string' ? { core7_asm: elabRes.core7_asm } : {}),
          declarations: elabRes.declarations ?? [],
          projections: {
            wen: projectUnifiedSurface(source, 'wen'),
            zh: projectUnifiedSurface(source, 'zh'),
            ascii: projectUnifiedSurface(source, 'ascii'),
          },
          overall_certification: HONEST_BOUNDARIES.overall_certification,
          boundaries: {
            ...HONEST_BOUNDARIES,
            ...(mirror.budget_note ? { budget_note: mirror.budget_note } : {}),
          },
          ...(mirror.budget_note ? { budget_note: mirror.budget_note } : {}),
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
      case 'abduce': {
        const cggMod = await getCgg();
        const elabMod = await getElab();
        let reqObj;
        if (typeof input === 'string') {
          if (input.trimStart().startsWith('{')) {
            const parsed = JSON.parse(input);
            if (!parsed || typeof parsed !== 'object' || Array.isArray(parsed)) {
              throw new Error('WenLi Op 17 JSON input must be an object with { text, context? }');
            }
            reqObj = {
              text: String(parsed.text ?? ''),
              context: typeof parsed.context === 'string' ? parsed.context : String(context ?? ''),
            };
          } else {
            reqObj = {
              text: input,
              context: typeof context === 'string' ? context : '',
            };
          }
        } else if (input && typeof input === 'object' && !Array.isArray(input)) {
          reqObj = {
            text: String(input.text ?? ''),
            context: typeof input.context === 'string' ? input.context : String(context ?? ''),
          };
        } else {
          throw new Error('WenLi Op 17 input must be Classical Chinese text or { text, context? }');
        }
        const slotRes = json(elabMod, 8, { action: 'analyze_clause', text: reqObj.text });
        const res = json(cggMod, 17, reqObj);
        const fiberIrUnit = buildUnifiedFiberIrUnit(slotRes, res);
        const gateRes = json(elabMod, 7, { action: 'inspect', fiber_ir: fiberIrUnit });
        const slotBlocked = Boolean(slotRes?.fw2_taint?.forbid_lean_anchors)
          || Boolean(slotRes?.unmapped_loci?.length)
          || Boolean(slotRes?.meta_forks?.length);
        return {
          ...res,
          cgg_op: 17,
          mode_tab: 'wenli_abduce',
          pipeline_schema: 'wenli-unified-pipeline-v1',
          slot_dispatch: slotRes,
          fiber_ir_gate: gateRes,
          unified_sealable: Boolean(res?.mode?.sealable && gateRes?.sealable && !slotBlocked),
          overall_certification: res?.certification ?? 'NEVER_CERTIFIED_BY_FINITE_LOGS',
          input_snapshot: reqObj,
        };
      }
      case 'yu_trace':
      case 'cgg': {
        const cggMod = await getCgg();
        if (tab === 'yu_trace' || (input && typeof input === 'object' && input.replay_trace === true)) {
          return replayYuProseToTrace({
            cggInvoke: (opNum, payloadObj) => json(cggMod, opNum, payloadObj),
            verifyDcert: (certRaw, goalRaw) => verify(parseBinaryInput(certRaw), parseBinaryInput(goalRaw)),
            input,
          });
        }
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
        if (input && typeof input === 'object' && (input.schema === 'daoli-trace-v1' || input.schema_version === 'daoli-trace-v1')) {
          return handle({ tab: 'guard', input });
        }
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
      case 'sitop_compare':
        return runSitopCompare({
          input,
          tryGetModuleInvoker,
          readDistJson: (f) => readDistJson(f, true),
          getElab,
          verifyDualMirror,
        });
      case 'sitop_tamper':
        return runSitopTamper({
          input,
          getElab,
          handleElab: (src) => handle({ tab: 'elab', input: src }),
          verifyDualMirror,
          applyDcertTamper,
        });
      case 'core7_print':
        return runCore7Print({
          input,
          getElab,
          handleElab: (src) => handle({ tab: 'elab', input: src }),
        });
      case 'self_proof_chain':
        return runSelfProofChain({
          input,
          tryGetModuleInvoker,
          readDistBytes: readDistBytesOptional,
          readDistJson: (f) => readDistJson(f, true),
          sha256WithKernel,
          handleElab: (src) => handle({ tab: 'elab', input: src }),
          verifyDualMirror,
          applyDcertTamper,
        });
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
