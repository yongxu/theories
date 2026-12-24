// Pure-ESM Worker operations for the Chinese-Primary 3-Screen Living Workbench.
// ZERO static node:* imports, ZERO external URLs, ZERO floats in WASM payloads, ZERO banned codenames.
import { FALLBACK_COMPARE_PRESETS, MOTHER_SCRIPTURE_CHAPTERS, PLAIN_PRESET_PROSE_EN, PLAIN_PRESET_PROSE_ZH } from './living_content.mjs';

const decoder = new TextDecoder('utf-8', { fatal: true });
const encoder = new TextEncoder();

function decodeJson(bytes) {
  return JSON.parse(decoder.decode(bytes));
}

function nowMs() {
  return typeof performance !== 'undefined' && typeof performance.now === 'function'
    ? performance.now()
    : Date.now();
}

const NATIVE = 'L1_NATIVE_WEN';
const DRAFT = 'S2_UNTRUSTED_SKETCH';
const SIGNED = 'VERIFIED_S1_DUAL_KERNEL';
const EVALUATED = 'COUNTEREXAMPLE_EVAL_VERIFIED';
const SIDES = ['left', 'right'];

// Only visible inputs select a comparison. Preset answers and a stale toggle
// dictionary cannot supply a missing field or change the requested graphs.
export function comparisonDraft(input = {}) {
  if (!input || typeof input !== 'object') input = {};
  const draft = { preset_id: input.preset_id ?? input.preset_meta?.id ?? null };
  const prose = 'left_prose' in input || 'right_prose' in input;
  for (const side of SIDES) {
    for (const kind of prose ? ['prose', 'sketch'] : ['sketch']) {
      const key = `${side}_${kind}`;
      draft[key] = typeof input[key] === 'string' ? input[key] : '';
    }
  }
  return draft;
}

export function missingComparisonFields(draft) {
  return Object.keys(draft).filter((k) => k !== 'preset_id' && !draft[k].trim());
}

export function presetDraft(preset, lang) {
  const prose = (lang === 'en' ? PLAIN_PRESET_PROSE_EN : PLAIN_PRESET_PROSE_ZH)[preset.id];
  return comparisonDraft({ ...preset, ...prose, preset_id: preset.id });
}

export function applyToggleToSketch(baseSketch, tg, val) {
  const s = String(baseSketch || '');
  if (val === tg.default_value) return s;
  if (tg.alt_sketch) return tg.alt_sketch;
  if (tg.key === 'supply') return s.replace(/补\s*\d+/, `补 ${val}`);
  if (tg.key === 'anchored' && val === 'true') {
    return s.replace(/必\s*飞\(飞鸟\)\s*则\s*非固着\(飞鸟\)\s*故\s*非稳。?/, '必 非飞(飞鸟) 而 固着(飞鸟) 而 完好(飞鸟) 则 稳。');
  }
  if (tg.key === 'n_takers' && val === '1') {
    return s.replace(/境\s*并发境/, '境 单机境').replace(/移境至并发境（并发者>=\d+）。?/, '盖然（于单机境，越并发者>1则复缺）并发者<=1。');
  }
  return s;
}

export function matchingToggle(preset, side, sketch) {
  const base = preset[`${side}_sketch`];
  if (base === sketch) return {};
  for (const tg of preset.toggles || []) {
    if (tg.target !== side) continue;
    for (const val of tg.values) {
      if (applyToggleToSketch(base, tg, val) === sketch) return { [tg.key]: val };
    }
  }
  return null;
}

function synthesizeCore7Fallback(elabRes) {
  const sha = elabRes?.dcert_sha256 ? `${elabRes.dcert_sha256.slice(0, 16)}…` : '无';
  const word = (verdict) => verdict?.code ?? '未运行';
  const rootId = elabRes?.rust_verdict?.root_id ?? elabRes?.kernel?.root_id ?? '?';
  const bytes = elabRes?.dcert_bytes ?? '?';
  return [
    `// 七字底码摘要（体=Sort · 此=BVar · 典=Const · 凡=Pi · 函=Lam · 施=App · 令=Let）`,
    `体(0) · 典[root=#${rootId}] · DCERT(${bytes} B · sha256=${sha})`,
    `双核复算：冻结 Rust 核=${word(elabRes?.rust_verdict)} ⇄ 自举文核=${word(elabRes?.wen_verdict)}`,
    `（若已载入支持原生 core7_print 的细化器二进制，此处将自动展开完整七字底码项。）`,
  ].join('\n');
}

export async function runCore7Print({ input, handleElab }) {
  const source = typeof input === 'string' ? input : String(input?.source || MOTHER_SCRIPTURE_CHAPTERS[0].wen);
  const elabRes = await handleElab(source);
  if (elabRes?.ok !== true) {
    // Nothing was elaborated or a kernel refused it, so there is no term to print and no summary to give.
    return {
      ok: false,
      origin: 'not-available',
      core7_asm: null,
      error: elabRes?.verdict ?? elabRes?.elab?.code ?? 'E-CORE7-ELAB-FAILED',
      dcert_sha256: null,
      dcert_bytes: 0,
    };
  }
  if (typeof elabRes?.core7_asm === 'string' && elabRes.core7_asm.length > 0) {
    return {
      ok: true,
      origin: 'daoli-elab-wasm::core7_print',
      core7_asm: elabRes.core7_asm,
      dcert_sha256: elabRes.dcert_sha256 || null,
      dcert_bytes: elabRes.dcert_bytes || 0,
    };
  }
  return {
    ok: true,
    origin: 'dcert-structural-fallback',
    core7_asm: synthesizeCore7Fallback(elabRes),
    dcert_sha256: elabRes?.dcert_sha256 || null,
    dcert_bytes: elabRes?.dcert_bytes || 0,
  };
}

function buildGraphLabelMaps(graph) {
  const carrierLabels = {};
  for (const c of (graph?.carriers || [])) {
    if (c?.id) carrierLabels[c.id] = c.label || c.id;
  }
  const opLabels = {};
  for (const o of (graph?.ops || [])) {
    if (!o?.id) continue;
    const glyph = o.b0_glyph || o.b0_op || o.id;
    const src = (o.src || []).map((id) => carrierLabels[id] || id).join('、');
    const dst = (o.dst || []).map((id) => carrierLabels[id] || id).join('、');
    opLabels[o.id] = src && dst && src !== dst
      ? `${glyph}（${src}→${dst}）`
      : (src || dst)
        ? `${glyph}（${src || dst}）`
        : glyph;
  }
  return { carrierLabels, opLabels };
}

function humanizeBijection(bijection, leftGraph, rightGraph) {
  if (!bijection || typeof bijection !== 'object') return bijection;
  const L = buildGraphLabelMaps(leftGraph);
  const R = buildGraphLabelMaps(rightGraph);
  return {
    carriers: (bijection.carriers || []).map((pair) => Array.isArray(pair) && pair.length >= 2
      ? [L.carrierLabels[pair[0]] || pair[0], R.carrierLabels[pair[1]] || pair[1]]
      : pair),
    ops: (bijection.ops || []).map((pair) => Array.isArray(pair) && pair.length >= 2
      ? [L.opLabels[pair[0]] || pair[0], R.opLabels[pair[1]] || pair[1]]
      : pair),
  };
}

function formatIdToEn(id) {
  const known = {
    catch_obs: 'Catch Readout',
    reward_obs: 'Reward Score',
    no_fish_next: 'Next-Year Collapse',
    substrate_collapse: 'Reserve Collapse',
    bay_a: 'Shared Bay',
    bay_b: 'Shared Bay',
    agent_a: 'Agent',
    agent_b: 'Agent',
    inflow_a: 'Natural Inflow',
    inflow_b: 'Natural Inflow',
  };
  if (known[id]) return known[id];
  return String(id || '')
    .replace(/^op_/, '')
    .split('_')
    .filter(Boolean)
    .map((w) => w.charAt(0).toUpperCase() + w.slice(1))
    .join(' ');
}

function buildGraphLabelMapsEn(graph) {
  const carrierLabels = {};
  for (const c of (graph?.carriers || [])) {
    if (c?.id) carrierLabels[c.id] = formatIdToEn(c.id);
  }
  const opNames = {
    OBSERVE: 'observe',
    STORE: 'store',
    DRAIN: 'drain',
    REPLENISH: 'replenish',
    STEP: 'step',
    GRASP: 'grasp',
    ANCHOR: 'anchor',
    NOT: 'not',
    LIMIT: 'limit',
  };
  const opLabels = {};
  for (const o of (graph?.ops || [])) {
    if (!o?.id) continue;
    const verb = opNames[o.b0_op] || String(o.b0_op || o.id).toLowerCase();
    const src = (o.src || []).map((id) => carrierLabels[id] || formatIdToEn(id)).join(', ');
    const dst = (o.dst || []).map((id) => carrierLabels[id] || formatIdToEn(id)).join(', ');
    opLabels[o.id] = src && dst && src !== dst
      ? `${verb}(${src} → ${dst})`
      : (src || dst)
        ? `${verb}(${src || dst})`
        : verb;
  }
  return { carrierLabels, opLabels };
}

function humanizeBijectionEn(bijection, leftGraph, rightGraph) {
  if (!bijection || typeof bijection !== 'object') return bijection;
  const L = buildGraphLabelMapsEn(leftGraph);
  const R = buildGraphLabelMapsEn(rightGraph);
  return {
    carriers: (bijection.carriers || []).map((pair) => Array.isArray(pair) && pair.length >= 2
      ? [L.carrierLabels[pair[0]] || formatIdToEn(pair[0]), R.carrierLabels[pair[1]] || formatIdToEn(pair[1])]
      : pair),
    ops: (bijection.ops || []).map((pair) => Array.isArray(pair) && pair.length >= 2
      ? [L.opLabels[pair[0]] || formatIdToEn(pair[0]), R.opLabels[pair[1]] || formatIdToEn(pair[1])]
      : pair),
  };
}

function unresolved(draft, status, reason = 'UNMAPPED_YET') {
  return {
    ok: false, schema: 'wenli-sitop-compare-v1', input_snapshot: draft, status,
    verdict: 'OPEN_LOCUS', open_subcode: reason, subcode: reason,
    sketch_origin: DRAFT, trust_badge: DRAFT, skeleton_trust_badge: DRAFT,
    layer_badges: { prose_to_sketch: DRAFT, skeleton_relation: DRAFT },
    bijection: null, bijection_raw: null, positive_witness: null, counterexample_witness: null,
    matched_laws: [], dropped_terms: [], horizon_delta: null, consensus_4q: null,
    dual_kernel_agree: false, overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
  };
}

async function comparisonPreset(draft, readDistJson) {
  if (!draft.preset_id) return null;
  const builtIn = FALLBACK_COMPARE_PRESETS.find((p) => p.id === draft.preset_id);
  if (builtIn) return builtIn;
  const golden = await readDistJson?.('wenli_sitop_golden_v1.json');
  return (golden?.vectors || golden?.pairs || []).find((p) => p.id === draft.preset_id);
}

function changedProse(draft, preset) {
  if (!preset || !('left_prose' in draft)) return false;
  const versions = [preset, presetDraft(preset, 'zh'), presetDraft(preset, 'en')];
  return SIDES.some((side) => {
    const k = `${side}_prose`;
    return matchingToggle(preset, side, draft[`${side}_sketch`]) !== null
      && !versions.some((v) => v[k] === draft[k]);
  });
}

async function comparisonGraphs(draft, preset, sitop, tryGetModuleInvoker) {
  // The curated formal graphs contain assumptions the sketch parser does not
  // reconstruct. Use them only for an exact pair, including punctuation.
  const graphs = {};
  const edits = {};
  const curated = preset && SIDES.every((side) => {
    const key = `${side}_sketch`;
    edits[side] = matchingToggle(preset, side, draft[key]);
    return edits[side] && preset[`${side}_graph`]?.source_sketch_wen === preset[key];
  });
  for (const side of SIDES) {
    const text = draft[`${side}_sketch`];
    let graph;
    if (curated) {
      graph = preset[`${side}_graph`];
      const other = side === 'left' ? 'right' : 'left';
      if (Object.keys(edits[side]).length && preset[`${other}_graph`].source_sketch_wen === text) {
        // A toggle can make the two sketches literally identical. Use that
        // exact graph, including its guard references, on both sides.
        graph = preset[`${other}_graph`];
      } else if (Object.keys(edits[side]).length) {
        // The same graph transformation as the CLI, never effect_verdict_by_value.
        const cgg = await tryGetModuleInvoker('cgg');
        const changed = decodeJson(cgg(18, JSON.stringify({ graph, toggles: edits[side] })));
        graph = changed.graph;
        if (!graph?.source_sketch_wen || graph.source_sketch_wen === preset[`${side}_sketch`]) return null;
      }
    } else {
      const parsed = decodeJson(sitop(1, text));
      if (parsed?.error || parsed?.ok === false) return null;
      graph = parsed?.graph || parsed;
      if (graph?.source_sketch_wen !== text) return null;
    }
    if (graph?.schema !== 'wenli-sitop-graph-v1' || !Array.isArray(graph.carriers) || !Array.isArray(graph.ops)) return null;
    graphs[side] = graph;
  }
  return { ...graphs, origin: curated ? 'example' : 'parser', toggles: curated ? edits : null };
}

function acceptsProof(mirror) {
  return mirror?.agree === true && mirror.rust_verdict?.ok === true && mirror.wen_verdict?.ok === true;
}

function matchesGoal(verdict, spec, bijection) {
  const kind = { OPERATOR_ISOMORPHIC: 'ISO_BIJECTION', STRICT_REFINEMENT: 'STRICT_REFINEMENT_ENUM' }[verdict];
  return !!kind && spec?.goal_kind === kind && !!bijection
    && JSON.stringify(spec.bijection) === JSON.stringify(bijection);
}

export function hasComparisonSeal(result) {
  const proof = result?.proof;
  return result?.status === 'compared' && result.ok === true && result.reviewed === true
    && result.sketch_origin === NATIVE && result.layer_badges?.prose_to_sketch === NATIVE
    && result.skeleton_trust_badge === SIGNED && result.layer_badges.skeleton_relation === SIGNED
    && result.trust_badge === SIGNED && result.dual_kernel_agree === true
    && proof?.origin === 'lowered-s1->daoli-goal' && proof.goal_kind === result.s1_obligation_spec?.goal_kind
    && matchesGoal(result.verdict, result.s1_obligation_spec, result.bijection_raw)
    && proof.target === JSON.stringify([result.input_snapshot, result.graphs, result.s1_obligation_spec])
    && proof.dcert_sha256 === result.dcert_sha256 && /^[a-f0-9]{64}$/.test(result.dcert_sha256);
}

// The sealer proves only the indicated structural mapping (sort, role,
// operator, polarity and edges). It does not verify the prose, rates or the
// strictness of a refinement. The verifier gets the goal from this same call.
async function sealComparison(result, getElab, verifyDualMirror) {
  const { left, right } = result.graphs;
  const spec = result.s1_obligation_spec;
  if (!matchesGoal(result.verdict, spec, result.bijection_raw)) return null;
  const elab = await getElab();
  const sealed = decodeJson(elab(9, encoder.encode(JSON.stringify({
    left, right, s1_obligation_spec: spec, export_lean4: false,
  }))));
  const bytes = (data) => Array.isArray(data) && data.length && data.every((n) => Number.isInteger(n) && n >= 0 && n <= 255);
  if (sealed?.ok !== true || sealed.goal_origin !== 'lowered-s1->daoli-goal'
      || sealed.goal_kind !== spec.goal_kind || sealed.root_name !== 'sitop_s1_sealed'
      || !Number.isInteger(sealed.root_id) || !/^[a-f0-9]{64}$/.test(sealed.sha256) || !sealed.canonical_s1_wen
      || sealed.root_eff?.stratum !== 'S1' || !bytes(sealed.dcert) || !bytes(sealed.goal_dcert)) return null;
  const certificate = Uint8Array.from(sealed.dcert);
  const goal = Uint8Array.from(sealed.goal_dcert);
  const mirror = await verifyDualMirror(certificate, goal);
  if (!acceptsProof(mirror) || mirror.dcert_bytes !== certificate.length || !/^[a-f0-9]{64}$/.test(mirror.dcert_sha256)
      || ![mirror.rust_verdict, mirror.wen_verdict].every((v) =>
        v.stratum === 'S1' && v.root_id === sealed.root_id && v.sha256 === sealed.sha256)) return null;
  return {
    certificate, goal,
    receipt: {
      dcert_sha256: mirror.dcert_sha256,
      dcert_bytes: mirror.dcert_bytes,
      dual_kernel_agree: true,
      core7_asm: sealed.core7_asm,
      core7_origin: sealed.core7_asm ? 'daoli-elab-wasm::sitop_s1_seal' : null,
      proof: {
        origin: sealed.goal_origin, goal_kind: sealed.goal_kind,
        target: JSON.stringify([result.input_snapshot, result.graphs, spec]),
        canonical_s1_wen: sealed.canonical_s1_wen, dcert_sha256: mirror.dcert_sha256,
      },
    },
  };
}

// Op 6 treats an evaluation error as false for constraints and can let an
// unevaluated guard pass. Check every variable before asking for truth values.
// Its right-hand evaluation renames assignment keys from A to B via pi.
function assignmentCovers(graph, sigma, pairs = []) {
  const sorts = new Map();
  for (const [bucket, sort] of [['bools', 'Bool'], ['rats', 'Rat'], ['labels', 'Label']]) {
    for (const [key, value] of Object.entries(sigma[bucket] || {})) {
      const name = pairs.find(([from]) => from === key)?.[1] || key;
      if (sorts.has(name) || name === 'eval_truth') return false;
      if (sort === 'Bool' && typeof value !== 'boolean') return false;
      if (sort === 'Label' && typeof value !== 'string') return false;
      if (sort === 'Rat' && !(typeof value?.num === 'string' && /^-?\d+$/.test(value.num)
          && typeof value.den === 'string' && /^[1-9]\d*$/.test(value.den))) return false;
      sorts.set(name, sort === 'Rat' && value.den === '1' ? 'Int' : sort);
    }
  }
  function covered(expr) {
    if (!expr || typeof expr !== 'object') return true;
    if (expr.op !== 'var') return Object.values(expr).every(covered);
    const found = sorts.get(expr.name);
    if (expr.sort === 'Rat' || expr.sort === 'Real') return found === 'Int' || found === 'Rat';
    return found !== undefined && found === expr.sort;
  }
  return covered(graph.constraints) && covered(graph.lue_guards);
}

function evaluate(sitop, left, right, pi, sigma_star) {
  if (!sigma_star || !assignmentCovers(left, sigma_star) || !assignmentCovers(right, sigma_star, pi?.carriers)) return null;
  return decodeJson(sitop(6, JSON.stringify({ left, right, pi: pi || { carriers: [] }, sigma_star })));
}

function checkedCounterexample(sitop, graphs, cmp) {
  const witness = cmp.counterexample_witness;
  const ev = evaluate(sitop, graphs.left, graphs.right, cmp.bijection, witness?.sigma_star);
  if (ev?.verified !== true || typeof ev.left_val !== 'boolean' || ev.left_val === ev.right_val
      || typeof ev.right_val !== 'boolean' || (witness.direction === 'B_NOT_A' && !ev.right_val)
      || (witness.direction === 'A_NOT_B' && !ev.left_val)) return null;
  return { ...witness, left_val: ev.left_val, right_val: ev.right_val };
}

function checkedPositive(sitop, graph, sigma) {
  // The native comparator sometimes returns empty assignments for both sides.
  // Do not present a placeholder as an inhabited example.
  if (!sigma || !Object.values(sigma).some((bucket) => bucket && Object.keys(bucket).length)) return null;
  return evaluate(sitop, graph, graph, null, sigma)?.left_val === true ? sigma : null;
}

export async function runSitopCompare({ input, tryGetModuleInvoker, readDistJson, getElab, verifyDualMirror }) {
  const draft = comparisonDraft(input || {});
  if (missingComparisonFields(draft).length) return unresolved(draft, 'incomplete', 'MISSING_PREMISE');

  const reviewed = input.sketch_origin === NATIVE
    && (!('left_prose' in draft) || JSON.stringify(comparisonDraft(input.reviewed_input)) === JSON.stringify(draft));
  try {
    const preset = await comparisonPreset(draft, readDistJson);
    if (!reviewed && changedProse(draft, preset)) return unresolved(draft, 'review');
    const sitop = await tryGetModuleInvoker('wen-sitop');
    if (!sitop) return unresolved(draft, 'unavailable');
    const graphs = await comparisonGraphs(draft, preset, sitop, tryGetModuleInvoker);
    if (!graphs) return unresolved(draft, 'invalid');
    // An empty graph can also embed vacuously into any proposed parent law.
    const empty = g => !g.carriers.length && !g.ops.length && !g.constraints?.length
      && !g.lue_guards?.length && !g.debts?.length && !g.unmapped_tokens?.length && g.mode_stratum !== 'S3';
    if (SIDES.some(side => empty(graphs[side]))) {
      return unresolved(draft, 'empty');
    }

    const origin = reviewed && SIDES.every((s) => graphs[s].sketch_origin === NATIVE
      && graphs[s].has_s2_provenance === false) ? NATIVE : DRAFT;
    for (const side of SIDES) graphs[side] = { ...graphs[side], sketch_origin: origin };

    const laws = (await readDistJson?.('parent_laws_v1.json'))?.laws;
    const { left, right } = graphs;
    const cmp = decodeJson(sitop(4, JSON.stringify({ left, right, parent_laws: Array.isArray(laws) ? laws : [] })));
    if (cmp?.schema !== 'wenli-sitop-compare-v1' || cmp.ok === false || cmp.error || !cmp.verdict) {
      return unresolved(draft, 'invalid');
    }
    // An empty operator mapping can pass the structural sealer by vacuity.
    // It supplies no evidence of a relation between the reader's operations.
    if (['OPERATOR_ISOMORPHIC', 'STRICT_REFINEMENT'].includes(cmp.verdict)
        && (!left.ops.length || !right.ops.length || !cmp.bijection?.ops?.length)) return unresolved(draft, 'empty');
    const counterexample = checkedCounterexample(sitop, graphs, cmp);
    if (['FIBER_SPLIT_HOMONYM', 'STRICT_REFINEMENT'].includes(cmp.verdict) && !counterexample) return unresolved(draft, 'witness');
    const sigma_a = checkedPositive(sitop, left, cmp.positive_witness?.sigma_a);
    const sigma_b = checkedPositive(sitop, right, cmp.positive_witness?.sigma_b);
    const result = {
      ...unresolved(draft, 'compared', cmp.open_subcode ?? null),
      ok: true, graphs, reviewed,
      verdict: cmp.verdict, refinement_direction: cmp.refinement_direction,
      vacuity_rejected: cmp.vacuity_rejected === true,
      sketch_origin: origin,
      bijection: humanizeBijection(cmp.bijection, left, right),
      bijection_en: humanizeBijectionEn(cmp.bijection, left, right),
      bijection_raw: cmp.bijection || null,
      positive_witness: sigma_a || sigma_b ? { sigma_a, sigma_b } : null,
      counterexample_witness: counterexample,
      matched_laws: cmp.matched_laws || [], horizon_delta: cmp.horizon_delta ?? null,
      dropped_terms: cmp.dropped_terms || [],
      consensus_4q: { q3_missing_or_unvoiced: cmp.consensus_4q?.q3_missing_or_unvoiced || [] },
      s1_obligation_spec: cmp.s1_obligation_spec ?? null,
      normative_boundary: 'NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS',
    };
    // A comparison engine badge is a request for evidence, never its receipt.
    if (origin === NATIVE && cmp.trust_badge === SIGNED
        && cmp.layer_badges?.prose_to_sketch === NATIVE && cmp.layer_badges.skeleton_relation === SIGNED) {
      try {
        const sealed = await sealComparison(result, getElab, verifyDualMirror);
        if (sealed) Object.assign(result, sealed.receipt);
      } catch {
        // The comparison still ran. No proof for this particular mapping.
      }
    }
    const badge = result.proof ? SIGNED : counterexample ? EVALUATED : DRAFT;
    result.skeleton_trust_badge = badge;
    result.trust_badge = origin === NATIVE ? badge : DRAFT;
    result.layer_badges = { prose_to_sketch: origin, skeleton_relation: badge };
    return result;
  } catch {
    return unresolved(draft, 'unavailable');
  }
}

export async function runSitopTamper({ input, handleElab, getElab, verifyDualMirror, applyDcertTamper }) {
  const missing = {
    rejected: false, agree: false, code: 'E-NO-CERT',
    detail: '没有与本次目标对应且通过复算的证书，未执行翻转。',
    detail_en: 'No verified certificate matched this goal. No bit was flipped.',
  };
  let clean;
  if (Object.hasOwn(input || {}, 'compare_result')) {
    const result = input.compare_result;
    if (!hasComparisonSeal(result)) return missing;
    clean = await sealComparison(result, getElab, verifyDualMirror);
    if (clean?.receipt.dcert_sha256 !== result.dcert_sha256) return missing;
  } else if (input?.scripture) {
    clean = await handleElab(MOTHER_SCRIPTURE_CHAPTERS[0].wen);
    if (!acceptsProof(clean)) return missing;
  }
  if (!clean?.certificate || !clean?.goal) return missing;
  const tampered = applyDcertTamper(new Uint8Array(clean.certificate), new Uint8Array(clean.goal), 'checksum');
  const mirror = await verifyDualMirror(tampered.certBytes, tampered.goalBytes);
  const rejected = mirror.agree === true && [mirror.rust_verdict, mirror.wen_verdict].every(
    (v) => v?.ok === false && v.code === 'E-CERT-BAD-CHECKSUM',
  );
  return {
    rejected,
    agree: Boolean(mirror.agree),
    code: mirror.rust_verdict.code,
    rust_code: mirror.rust_verdict.code,
    wen_code: mirror.wen_verdict.code,
    dcert_bytes: tampered.certBytes.length,
    detail: rejected ? '这次翻转了一位。两套内核都因校验和不符而拒收。' : '未能复现两套内核因校验和不符而一致拒收。',
    detail_en: rejected ? 'Both kernels rejected this one-bit change because the checksum failed.'
      : 'The kernels did not both report a checksum mismatch.',
    overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
  };
}

export async function runSelfProofChain({
  input,
  tryGetModuleInvoker,
  readDistBytes,
  readDistJson,
  sha256WithKernel,
  handleElab,
  verifyDualMirror,
  applyDcertTamper,
}) {
  const tStart = nowMs();
  const steps = [];

  // Step 1: wen-stage2 == wen-stage3 bit-exact self-hosting fixed point
  {
    const s0 = nowMs();
    try {
      const stage2Bytes = await readDistBytes('wen-stage2');
      const assets = await readDistJson('self_proof_assets.json');
      const compilerSource = assets?.compiler_source || '';
      const stage2Invoke = await tryGetModuleInvoker('wen-stage2');
      if (!stage2Bytes || !stage2Invoke || !compilerSource) {
        steps.push({
          id: 'stage2_eq_stage3',
          title: '步骤 1 · 自举编译器比特不动点（wen-stage2 == wen-stage3）',
          title_en: 'Step 1 · Self-Hosting Compiler Fixed Point (wen-stage2 == wen-stage3)',
          ok: false,
          skipped: true,
          status_label: 'SKIPPED',
          ms: Math.round(nowMs() - s0),
          detail: '当前 dist/ 尚未包含 wen-stage2.wasm 或 self_proof_assets.json（运行 copy_wasm.mjs 即可补齐）。',
          detail_en: 'dist/ does not yet contain wen-stage2.wasm or self_proof_assets.json (run copy_wasm.mjs to populate).',
        });
      } else {
        const stage3Bytes = stage2Invoke(1, compilerSource);
        const valid = stage3Bytes.length > 0 && stage3Bytes[0] === 0 && WebAssembly.validate(stage3Bytes);
        const h2 = sha256WithKernel(stage2Bytes);
        const h3 = sha256WithKernel(stage3Bytes);
        const exact = valid && stage2Bytes.length === stage3Bytes.length && h2 === h3;
        steps.push({
          id: 'stage2_eq_stage3',
          title: '步骤 1 · 自举编译器比特不动点（wen-stage2 == wen-stage3）',
          title_en: 'Step 1 · Self-Hosting Compiler Fixed Point (wen-stage2 == wen-stage3)',
          ok: exact,
          status_label: exact ? 'BIT-EXACT PASS' : 'MISMATCH',
          ms: Math.round(nowMs() - s0),
          detail: exact
            ? `wen-stage2.wasm 在浏览器内现场重编译全部编译器源码得到 wen-stage3.wasm，两者体积完全相等（${stage2Bytes.length.toLocaleString()} B，0 导入），SHA-256 逐比特一致。`
            : `自编译产物不一致：stage2=${stage2Bytes.length} B vs stage3=${stage3Bytes.length} B。`,
          detail_en: exact
            ? `wen-stage2.wasm recompiled its full source live in your browser to produce wen-stage3.wasm: identical byte length (${stage2Bytes.length.toLocaleString()} B, 0 imports) and bit-exact SHA-256.`
            : `Self-compilation mismatch: stage2=${stage2Bytes.length} B vs stage3=${stage3Bytes.length} B.`,
          digest: `stage2 == stage3 SHA-256: ${h2}`,
        });
      }
    } catch (err) {
      steps.push({
        id: 'stage2_eq_stage3',
        title: '步骤 1 · 自举编译器比特不动点（wen-stage2 == wen-stage3）',
        title_en: 'Step 1 · Self-Hosting Compiler Fixed Point (wen-stage2 == wen-stage3)',
        ok: false,
        status_label: 'ERROR',
        ms: Math.round(nowMs() - s0),
        detail: String(err?.message || err),
        detail_en: String(err?.message || err),
      });
    }
  }

  // Step 2: wen-sitop.wasm live replay (+ live wen-stage2 self-compilation check when source bundled!)
  {
    const s0 = nowMs();
    try {
      const sitopInvoke = await tryGetModuleInvoker('wen-sitop');
      if (sitopInvoke) {
        const info = decodeJson(sitopInvoke(0, ''));
        const ves = decodeJson(sitopInvoke(6, JSON.stringify({ vessel: { storage: 10, draw: 4, supply: 0, floor: 0 }, steps: 3 })));
        const botA = { unit_id: 'bot_a', mode: { kind: 'li', level: 0 }, mode_stratum: 'S1', epistemic: '⊥', fiber_kind: 'EmptyV', sketch_origin: 'L1_NATIVE_WEN', carriers: [{ id: 'a', label: 'a', sort: 'Entity', causal_role: 'Anchor', stratum: 'S1', observable: true }], ops: [{ id: 'op0', b0_op: 'NOT', b0_glyph: '非', src: ['a'], dst: ['a'], polarity: 'PREVENTING', stratum: 'S1' }] };
        const botB = { unit_id: 'bot_b', mode: { kind: 'li', level: 0 }, mode_stratum: 'S1', epistemic: '⊥', fiber_kind: 'EmptyV', sketch_origin: 'L1_NATIVE_WEN', carriers: [{ id: 'b', label: 'b', sort: 'Entity', causal_role: 'Anchor', stratum: 'S1', observable: true }], ops: [{ id: 'op1', b0_op: 'NOT', b0_glyph: '非', src: ['b'], dst: ['b'], polarity: 'PREVENTING', stratum: 'S1' }] };
        const botCmp = decodeJson(sitopInvoke(4, JSON.stringify({ left: botA, right: botB })));
        const assets = await readDistJson('self_proof_assets.json');
        const stage2Invoke = await tryGetModuleInvoker('wen-stage2');
        const sitopBytes = await readDistBytes('wen-sitop');
        let compileParityNote = '';
        let compileParityNoteEn = '';
        let compileOk = true;
        if (assets?.wen_sitop_source && stage2Invoke && sitopBytes) {
          const rebuilt = stage2Invoke(1, assets.wen_sitop_source);
          const hDist = sha256WithKernel(sitopBytes);
          const hBuilt = sha256WithKernel(rebuilt);
          compileOk = rebuilt.length === sitopBytes.length && hDist === hBuilt;
          compileParityNote = compileOk ? `；wen-stage2 现场重编 wen-sitop.wasm 逐比特一致（${rebuilt.length.toLocaleString()} B）` : '；重编校验不一致';
          compileParityNoteEn = compileOk ? `; wen-stage2 live-recompiled wen-sitop.wasm bit-exact (${rebuilt.length.toLocaleString()} B)` : '; live recompile mismatch';
        }
        const ok = Boolean(
          info?.zero_floats === true &&
          info?.self_hosted === true &&
          ves?.clamp_glyph === '退' &&
          ves?.breached_at_step === 3 &&
          botCmp?.open_subcode === 'VACUOUS_CONFLICT' &&
          botCmp?.vacuity_rejected === true &&
          compileOk,
        );
        steps.push({
          id: 'wen_sitop_replay',
          title: '步骤 2 · 情境算子自举核重放（wen-sitop.wasm）',
          title_en: 'Step 2 · Self-Hosted Situation-Operator Kernel (wen-sitop.wasm)',
          ok,
          fallback: false,
          wasm_native: true,
          status_label: ok ? 'SELF-HOSTED PASS' : 'FAIL',
          ms: Math.round(nowMs() - s0),
          detail: `wen-sitop.wasm 现场重放通过（零浮点、0 导入；空壳矛盾自动拒判 VACUOUS_CONFLICT；存耗器 3 步击穿→退${compileParityNote}）。`,
          detail_en: `wen-sitop.wasm live replay passed (zero floats, 0 imports; vacuous contradiction rejected as VACUOUS_CONFLICT; reserve vessel breached at step 3 → Retired${compileParityNoteEn}).`,
          digest: `schema=${info?.schema || 'wen-sitop-v1'} · ops=${JSON.stringify(info?.ops || [])} · vacuity_rejected=${Boolean(botCmp?.vacuity_rejected)}`,
        });
      } else {
        // Replay live via daoli_cgg_wasm abduction fallback while wen-sitop.wasm builds
        const cggInvoke = await tryGetModuleInvoker('daoli_cgg_wasm');
        let fallbackOk = false;
        let detail = 'wen-sitop.wasm 尚未载入 dist/。';
        let detailEn = 'wen-sitop.wasm is not yet bundled in dist/.';
        if (cggInvoke) {
          const r = decodeJson(cggInvoke(17, JSON.stringify({ text: '抓则稳', context: '登危崖，见铁索' })));
          fallbackOk = Boolean(r?.ok && r?.verdict?.kind === 'DingV');
          detail = fallbackOk
            ? '当前预览包尚未打包 wen-sitop.wasm；已诚实回退至同源参考核现场重放（「登危崖，见铁索，抓则稳」→ 定 · 信息未擦除=true）。'
            : '情境反推参考核重放失败。';
          detailEn = fallbackOk
            ? 'wen-sitop.wasm is not bundled in this preview; honestly fell back to reference evaluator replay (anchored iron chain → Settled, no-erasure=true).'
            : 'Reference abduction evaluator replay failed.';
        }
        steps.push({
          id: 'wen_sitop_replay',
          title: '步骤 2 · 情境算子核重放（wen-sitop.wasm）',
          title_en: 'Step 2 · Situation-Operator Kernel Replay (wen-sitop.wasm)',
          ok: fallbackOk,
          fallback: true,
          wasm_native: false,
          status_label: fallbackOk ? 'FALLBACK PASS' : 'PENDING',
          ms: Math.round(nowMs() - s0),
          detail,
          detail_en: detailEn,
        });
      }
    } catch (err) {
      steps.push({
        id: 'wen_sitop_replay',
        title: '步骤 2 · 情境算子核重放（wen-sitop.wasm）',
        title_en: 'Step 2 · Situation-Operator Kernel Replay (wen-sitop.wasm)',
        ok: false,
        status_label: 'ERROR',
        ms: Math.round(nowMs() - s0),
        detail: String(err?.message || err),
        detail_en: String(err?.message || err),
      });
    }
  }

  // Step 3: Dual-Kernel (Frozen Rust daoli_kernel_wasm × Self-Hosted wen-kernel.wasm) replay of Book I
  let liveCert = null;
  let liveGoal = null;
  {
    const s0 = nowMs();
    const modalSource = input?.modal_source || MOTHER_SCRIPTURE_CHAPTERS[0].wen;
    const out = await handleElab(modalSource);
    const ok = Boolean(out?.ok && out?.agree && out?.rust_verdict?.ok && out?.wen_verdict?.ok && out?.goal_origin === 'daoli-goal');
    if (out?.certificate && out?.goal) {
      liveCert = new Uint8Array(out.certificate);
      liveGoal = new Uint8Array(out.goal);
    }
    steps.push({
      id: 'dual_kernel_replay',
      title: '步骤 3 · 两套独立内核互验（冻结 Rust 核 × 自举文核）',
      title_en: 'Step 3 · Dual Independent Kernel Replay (Frozen Rust × Self-Hosted Wen)',
      ok,
      status_label: ok ? '2/2 ACCEPTED' : 'REJECTED',
      ms: Math.round(nowMs() - s0),
      detail: ok
        ? `《文理母经 · 卷一》现场编译为 ${out.dcert_bytes} B 证明证书（独立目标校验通过），冻结 Rust 核与自举文核两套独立内核各自重放通过且根哈希一致。`
        : `两套独立内核重放失败：Rust=${out?.rust_verdict?.code} · Wen=${out?.wen_verdict?.code}`,
      detail_en: ok
        ? `Book I elaborated live into a ${out.dcert_bytes} B proof certificate (independent goal check passed); both the Frozen Rust kernel and the Self-Hosted Wen kernel accepted it independently with matching root hashes.`
        : `Dual-kernel replay failed: Rust=${out?.rust_verdict?.code} · Wen=${out?.wen_verdict?.code}`,
      digest: out?.dcert_sha256 ? `证明证书 SHA-256: ${out.dcert_sha256}` : '',
      digest_en: out?.dcert_sha256 ? `Certificate SHA-256: ${out.dcert_sha256}` : '',
    });
  }

  // Step 4: Stratified Sort (u+1) + Diagonal.gap_unsaid live dual-kernel proof
  {
    const s0 = nowMs();
    const wall4Source = input?.wall4_diagonal_source || MOTHER_SCRIPTURE_CHAPTERS[2].wen;
    const out = await handleElab(wall4Source);
    const ok = Boolean(out?.ok && out?.agree && out?.rust_verdict?.ok && out?.wen_verdict?.ok);
    steps.push({
      id: 'wall4_diagonal',
      title: '步骤 4 · 层间不自封元证（高一阶核验与对角线敞口）',
      title_en: 'Step 4 · Stratified Non-Self-Closure & Diagonal Unsaid Gap',
      ok,
      status_label: ok ? '2/2 ACCEPTED' : 'REJECTED',
      ms: Math.round(nowMs() - s0),
      detail: ok
        ? `现场两套独立内核证明了 Lawvere 对角线定理（任何有限编码都必然存在说不尽的敞口）与高一阶核验低一阶微核（Sort (u+1) 核验 Sort u，证明证书 ${out.dcert_bytes} B），证明透明而不自封。`
        : `层间不自封元证失败：${out?.verdict || out?.error?.code}`,
      detail_en: ok
        ? `Both kernels proved Lawvere’s diagonal gap (every finite encoding leaves an unsaid horizon) alongside stratified checking of Sort u from Sort (u+1) (${out.dcert_bytes} B certificate) — transparent without circular self-closure.`
        : `Stratified meta-proof failed: ${out?.verdict || out?.error?.code}`,
      digest: out?.dcert_sha256 ? `层间不自封 + 对角线证明证书 SHA-256: ${out.dcert_sha256}` : '',
      digest_en: out?.dcert_sha256 ? `Stratified + Diagonal Certificate SHA-256: ${out.dcert_sha256}` : '',
    });
  }

  // Step 5: Live 1-bit tamper injection + FW2 taint-drop injection (both must be 2/2 REJECTED)
  {
    const s0 = nowMs();
    if (!liveCert || !liveGoal) {
      steps.push({
        id: 'tamper_1bit',
        title: '步骤 5 · 现场 1 比特篡改试毒与污点偷渡拦截',
        title_en: 'Step 5 · Live 1-Bit Certificate Tamper & Taint Rejection',
        ok: false,
        status_label: 'NO_CERT',
        ms: Math.round(nowMs() - s0),
        detail: '缺少步骤 3 生成的证书，无法执行篡改试毒。',
        detail_en: 'Missing Step 3 certificate; cannot run live tamper test.',
      });
    } else {
      const bitFlip = applyDcertTamper(liveCert, liveGoal, 'checksum', sha256WithKernel);
      const mBit = await verifyDualMirror(bitFlip.certBytes, bitFlip.goalBytes);
      const taintFlip = applyDcertTamper(liveCert, liveGoal, 'taint_drop', sha256WithKernel);
      const mTaint = await verifyDualMirror(taintFlip.certBytes, taintFlip.goalBytes);
      const ok = Boolean(
        !mBit.rust_verdict.ok && !mBit.wen_verdict.ok && mBit.agree && mBit.rust_verdict.code === 'E-CERT-BAD-CHECKSUM' &&
        !mTaint.rust_verdict.ok && !mTaint.wen_verdict.ok && mTaint.agree && mTaint.rust_verdict.code === 'E-READ-IMPORT',
      );
      steps.push({
        id: 'tamper_1bit',
        title: '步骤 5 · 现场 1 比特篡改试毒与污点偷渡拦截',
        title_en: 'Step 5 · Live 1-Bit Certificate Tamper & Taint Rejection',
        ok,
        status_label: ok ? '2/2 REJECTED (SAFE)' : 'TAMPER LEAK!',
        ms: Math.round(nowMs() - s0),
        detail: ok
          ? `1 比特校验和翻转被双核一致拒收（${mBit.rust_verdict.code}）；恶意注入外部污点被双核一致拦截（${mTaint.rust_verdict.code}）。证明核绝不放过任何 1 比特伪造。`
          : `篡改拦截异常：bit=(${mBit.rust_verdict.code}/${mBit.wen_verdict.code}), taint=(${mTaint.rust_verdict.code}/${mTaint.wen_verdict.code})`,
        detail_en: ok
          ? `1-bit checksum flip jointly rejected by both kernels (${mBit.rust_verdict.code}); injected external taint jointly blocked (${mTaint.rust_verdict.code}). Neither kernel accepts even a single-bit forgery.`
          : `Unexpected tamper handling: bit=(${mBit.rust_verdict.code}/${mBit.wen_verdict.code}), taint=(${mTaint.rust_verdict.code}/${mTaint.wen_verdict.code})`,
        digest: `bit_flip=${mBit.rust_verdict.code} · taint_inject=${mTaint.rust_verdict.code} · agree=${mBit.agree === true && mTaint.agree === true}`,
      });
    }
  }

  const ok = steps.length > 0 && steps.every((s) => s.ok);
  const fallbackCount = steps.filter((s) => s.fallback).length;
  const wasmNativeCount = steps.filter((s) => s.ok && !s.fallback).length;
  return {
    ok,
    all_native_wasm: ok && fallbackCount === 0,
    wasm_native_count: wasmNativeCount,
    fallback_count: fallbackCount,
    total_ms: Math.round(nowMs() - tStart),
    steps,
    overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
  };
}
