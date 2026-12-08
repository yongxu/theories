import { examples, stageExamples, stage0OnlyExamples, elabExamples, smtExamples, cggExamples, traceExamples } from './examples.mjs';
import { renderVisual } from './viz.mjs';
import { buildInteractiveOverlayEntry, materializeOverlayToWen, materializeOverlayToClassicalElab } from './worker.mjs';

const $ = (s) => document.querySelector(s);
const source = $('#source');
const output = $('#output');
const status = $('#status');
const visual = $('#visual');

const v2CggProseExamples = {
  'Op 15 · Prose 鲲观乙 (Interactive OPEN_LOCUS 依然未知)': '鲲观乙',
  'Op 15 · Prose 甲者，非甲观乙与彼也 (Ambiguous Multi-Parse Pin)': '甲者，非甲观乙与彼也',
  'Op 15 · Prose 抓栏杆不坠 (Law 1 / INTACT)': '抓栏杆不坠',
  'Op 15 · Prose 系统只看分数，时间长了就会越来越盲 (Guard 1 / PROJECTED)': '系统只看分数，时间长了就会越来越盲',
  'Op 15 · Prose 下雨天留客天留我不留 (Guard 2 SPPF + Rule 2 依然未知)': '下雨天留客天留我不留',
  'Op 15 · Prose 如是观之 (Rule 2 依然未知)': '如是观之',
};

const v2GuardExample = {
  schema_version: 'daoli-obs-v1',
  stratum: 'S2',
  verdict: 'HOLD_WITHIN_WINDOW',
  overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
  loci: [
    { id: 'obs', attrs: { ready: true }, allowed: ['observe'], blocked: [] },
    { id: 'tgt', attrs: { open: true }, allowed: ['act'], blocked: [] },
    { id: 'reserve', attrs: { intact: true }, allowed: ['sustain'], blocked: [] },
  ],
  couplings: [
    { observer: 'obs', observed: 'tgt', fiber_map: [['open', true]], disturbance: [] },
  ],
  unfolding_step: {
    preconditions_hold: true,
    mutated_loci: ['tgt'],
    observed_locus: 'reserve',
    expected_step_admissible: true,
  },
  trajectory: {
    nodes: ['q0', 'q1', 'q2'],
    initial: 'q0',
    transitions: [['q0', 'q1'], ['q1', 'q2'], ['q2', 'q2']],
    viable_nodes: ['q2'],
    captured_basin: [],
  },
};

const descriptions = {
  elab: ['Unified 文 3.0 · Dual-Mirror Proof & Wall-4 Workbench', 'Elaborate tactics in daoli-elab (incl. compress-v2 域.{u}/⟨a,b⟩, Modal/Firewall, Wall-4, M5.3 引 DAG), replay the .dcert independently on BOTH frozen Rust daoli_kernel_wasm v1.1 and self-hosted wen-kernel.wasm, and export 0-axiom Lean 4.', 'daoli-elab + Rust v1.1 ⇄ wen-kernel.wasm', 'Prove & mirror'],
  cgg: ['Chinese semantics & unfolding invariants, checked in the kernel', 'Dual-mode: enter natural Chinese prose for Op 15 SPPF Fiber-Chart (when exposed by daoli-cgg) or JSON Wire (Op 12 SemExpr, Op 13 VerbSchema, Op 14 UnfoldingState + Lean 4 export).', 'daoli-cgg.wasm (+ daoli-kernel)', 'Check in kernel'],
  surface: ['One expression, three surfaces', 'Parse, type-check and print through the live core.', 'daoli-core.wasm', 'Check expression'],
  referee: ['A witness, checked independently', 'Verify finite closure models, run PRC3 projection audits, replay portable DCERT v1.1 bundles (Op 5/6), or replay Alignment Guard Bus daoli-obs-v1 envelopes.', 'core + kernel v1.1 WASM', 'Find & verify'],
  smt: ['Exact-Rational Symbolic SMT', 'Solve QF_LRA + Bool + EUF or unbounded PRC3 projection-loss audits with zero floating-point math.', 'daoli-smt.wasm', 'Solve / audit'],
  monitor: ['What observation can refute', 'Monitor the four FB4 observables, or submit a Target C run/monitor request.', 'daoli-core.wasm', 'Run monitor'],
  stage0: ['From 文 to executable WASM', 'Inspect relevance and taint, then compile, instantiate and execute via Stage 0 or self-hosted Stage 2.', 'daoli-stage0.wasm', 'Compile & run'],
  rosetta: ['Rosetta Lexicon & Kernel Band Explorer', 'Search dist/hover_docs.json + dist/kernel_packages.json offline by glyph (道/理/界/盲/抓/当/常/如), keyword, ConstId Band (0/1/2), or Stratum (S1/S2/S3/U).', 'dist/hover_docs.json + kernel_packages.json', 'Filter Rosetta'],
};

let worker;
let nextId = 0;
let active = null;
let last = null;
let pending = 0;
let timer;
let debounce;
let kernelCeilings = null;
let pendingDcertBin = { dcertHex: '', goalHex: '' };
let cggOverlayEntries = [];
let cggDisambiguationPin = null;
const drafts = new Map();

function toHex(u8) {
  let out = '';
  for (let i = 0; i < u8.length; i++) out += u8[i].toString(16).padStart(2, '0');
  return out;
}

function exampleCatalogFor(tab) {
  if (tab === 'elab') return elabExamples;
  if (tab === 'smt') return smtExamples;
  if (tab === 'cgg') return { ...cggExamples, ...v2CggProseExamples };
  if (tab === 'stage0') return stageExamples;
  return null;
}

function populateExamples(tab) {
  const picker = $('#example');
  const cat = exampleCatalogFor(tab);
  picker.replaceChildren();
  $('#example-label').hidden = !cat;
  if (!cat) return;
  for (const name of Object.keys(cat)) {
    const opt = document.createElement('option');
    opt.value = name;
    opt.textContent = name;
    picker.append(opt);
  }
}

function currentBudgets() {
  const readInt = (id) => {
    const raw = $(id)?.value?.trim();
    if (!raw) return 0;
    const n = Number.parseInt(raw, 10);
    return Number.isFinite(n) && n > 0 ? n : 0;
  };
  return {
    max_steps: readInt('#budget-steps'),
    max_level_branches: readInt('#budget-branches'),
    max_traversals: readInt('#budget-traversals'),
    max_depth: readInt('#budget-depth'),
    max_alloc_bytes: readInt('#budget-alloc'),
  };
}

function applyKernelInfo(info) {
  if (!info?.ok || !info.ceilings) return;
  kernelCeilings = info.ceilings;
  const defaults = info.defaults ?? {};
  const map = [
    ['#budget-steps', 'max_steps'],
    ['#budget-branches', 'max_level_branches'],
    ['#budget-traversals', 'max_traversals'],
    ['#budget-depth', 'max_depth'],
    ['#budget-alloc', 'max_alloc_bytes'],
  ];
  for (const [sel, key] of map) {
    const input = $(sel);
    if (!input) continue;
    if (info.ceilings[key] !== undefined) input.max = String(info.ceilings[key]);
    if (defaults[key] !== undefined) input.placeholder = String(defaults[key]);
  }
}

function syncCggInteractiveControls() {
  const bar = $('#cgg-interactive-controls');
  if (!bar) return;
  bar.hidden = active !== 'cgg';
  const overlayStatus = $('#cgg-overlay-status');
  if (overlayStatus) {
    overlayStatus.textContent = cggOverlayEntries.length
      ? `Session overlay: ${cggOverlayEntries.length} (${cggOverlayEntries.map((e) => `${e.glyph}:${e.stratum}`).join(', ')})`
      : 'Session overlay: 0 entries';
  }
  const pinStatus = $('#cgg-pin-status');
  if (pinStatus) {
    pinStatus.textContent = cggDisambiguationPin?.ast_hash
      ? `Pin: ${cggDisambiguationPin.ast_hash.slice(0, 12)}`
      : 'Pin: none';
  }
  const matBtn = $('#cgg-materialize-wen');
  if (matBtn) matBtn.disabled = cggOverlayEntries.length === 0;
  const clearOverlayBtn = $('#cgg-clear-overlay');
  if (clearOverlayBtn) clearOverlayBtn.disabled = cggOverlayEntries.length === 0;
  const clearPinBtn = $('#cgg-clear-pin');
  if (clearPinBtn) clearPinBtn.hidden = !cggDisambiguationPin?.ast_hash;
}

function upsertCggOverlayEntries(rawEntries) {
  const built = rawEntries.map((raw) => buildInteractiveOverlayEntry(raw));
  const map = new Map(cggOverlayEntries.map((e) => [e.glyph, e]));
  for (const item of built) map.set(item.glyph, item);
  cggOverlayEntries = [...map.values()];
  cggDisambiguationPin = null;
  syncCggInteractiveControls();
}

function materializeCggEntriesToEditor(entriesToMaterialize) {
  const built = entriesToMaterialize.map((raw) => buildInteractiveOverlayEntry(raw));
  if (!built.length) return;
  const prelude = materializeOverlayToWen(built);
  const preludeLines = prelude.split('\n').filter(Boolean);
  const trimmed = source.value.trim();
  if (trimmed.startsWith('{')) {
    try {
      const parsed = JSON.parse(trimmed);
      if (typeof parsed.text === 'string') {
        const existingLines = new Set(parsed.text.split('\n').map((l) => l.trim()));
        const missing = preludeLines.filter((l) => !existingLines.has(l));
        parsed.text = missing.length ? `${missing.join('\n')}\n${parsed.text}` : parsed.text;
        delete parsed.lexicon_overlay;
        source.value = JSON.stringify(parsed, null, 2);
      }
    } catch {
      source.value = `${prelude}\n${source.value}`;
    }
  } else {
    const existingLines = new Set(source.value.split('\n').map((l) => l.trim()));
    const missing = preludeLines.filter((l) => !existingLines.has(l));
    source.value = missing.length ? `${missing.join('\n')}\n${source.value}` : source.value;
  }
  const materializedGlyphs = new Set(built.map((e) => e.glyph));
  const classicalElabSnippet = materializeOverlayToClassicalElab(built);
  if (classicalElabSnippet && typeof window !== 'undefined') {
    window.__daoliLastMaterializedClassicalElab = classicalElabSnippet;
  }
  cggOverlayEntries = cggOverlayEntries.filter((e) => !materializedGlyphs.has(e.glyph));
  cggDisambiguationPin = null;
  syncCggInteractiveControls();
}

function syncRefereeSubControls() {
  const isRef = active === 'referee';
  const mode = $('#referee-mode').value;
  const elabCtrl = $('#elab-tamper-controls');
  if (elabCtrl) elabCtrl.hidden = active !== 'elab';
  $('#dcert-controls').hidden = !(isRef && mode === 'dcert');
  $('#guard-controls').hidden = !(isRef && mode === 'guard');
  $('#rosetta-controls').hidden = active !== 'rosetta';
  syncCggInteractiveControls();
  if (isRef) {
    if (mode === 'dcert') {
      $('#source-label').textContent = 'DCERT JSON { dcert, goal } OR HEX/BASE64';
      $('#run').textContent = 'Verify DCERT (Op 5)';
    } else if (mode === 'guard') {
      $('#source-label').textContent = 'DAOLI-OBS-V1 OR DAOLI-TRACE-V1 (界体 / 行迹) ENVELOPE';
      $('#run').textContent = 'Replay Guard / Trace';
    } else {
      $('#source-label').textContent = 'JSON REQUEST';
      $('#run').textContent = descriptions.referee[3];
    }
  }
}

function startWorker() {
  worker = new Worker(new URL('./worker.mjs', import.meta.url), { type: 'module' });
  worker.onmessage = ({ data }) => {
    if (data.id === 'kernel-info-boot') {
      if (data.ok) applyKernelInfo(data.result);
      return;
    }
    if (data.id !== pending) return;
    clearTimeout(timer);
    pending = 0;
    $('#run').disabled = false;
    $('#stop').hidden = true;
    if (data.ok && data.result && typeof data.result.projected === 'string' && !('verdict' in data.result)) {
      source.value = data.result.projected;
      status.dataset.error = 'false';
      status.textContent = `Projected → ${data.result.surface}`;
      return;
    }
    if (data.ok && data.result?.certificate && data.result?.goal && data.result?.source && !('kernel' in data.result)) {
      const samplePayload = {
        dcert: toHex(new Uint8Array(data.result.certificate)),
        goal: toHex(new Uint8Array(data.result.goal)),
        note: 'Live S1 DCERT sample generated by daoli-elab',
      };
      source.value = JSON.stringify(samplePayload, null, 2);
      run();
      return;
    }
    const isErr = !data.ok || Boolean(data.result?.error) || ((active === 'elab' || active === 'cgg') && !data.result?.ok && data.result?.mode !== 'op15_capability_missing');
    status.dataset.error = String(isErr);
    status.textContent = isErr ? 'Rejected / Error' : 'Complete';
    if (!data.ok) {
      output.textContent = data.error;
      visual.hidden = true;
      return;
    }
    if (data.result?.mode === 'dcert_export' && last?.mode === 'dcert') {
      last = {
        ...last,
        lean4: data.result.lean4,
        lean4_export: data.result.kernel,
      };
    } else {
      last = data.result;
    }
    const shown = { ...last };
    delete shown.wasm;
    delete shown.certificate;
    delete shown.goal;
    delete shown.input_snapshot;
    delete shown.cache;
    if (shown.mode === 'rosetta' && Array.isArray(shown.entries) && shown.entries.length > 12) {
      shown.entries = shown.entries.slice(0, 12);
      shown.entries_truncated_in_raw_json = true;
    }
    output.textContent = JSON.stringify(shown, null, 2);
    const renderTab = active === 'referee' ? $('#referee-mode').value : active;
    renderVisual(visual, renderTab, last, {
      overlayEntries: cggOverlayEntries,
      pinnedAstHash: cggDisambiguationPin?.ast_hash ?? last?.pinned_ast_hash ?? null,
    });
    syncCggInteractiveControls();
    $('#summary').hidden = false;
    $('#summary').textContent =
      last.result !== undefined
        ? `Result: ${last.result} · ${last.byteLength.toLocaleString()} bytes · 0 imports (${last.compiler})`
        : active === 'cgg'
          ? [
              `Op ${last.cgg_op}`,
              last.verdict,
              last.fate ?? null,
              last.open_future_branch ?? last.branch ?? last.trajectory_branch ?? null,
              last.disturbance_branch ?? last.disturbance_status ?? last.coupling_status ?? null,
              `kernel_verified: ${Boolean(last.kernel_verified)}`,
              last.lean4 ? 'Lean 4 ready' : null,
              last.overall_certification,
            ].filter(Boolean).join(' · ')
        : last.mode === 'dcert'
          ? `${last.verdict} · root #${last.kernel?.root_id ?? '?'} · ${last.dcert_bytes} B · ${last.overall_certification}`
          : last.trace_mode || last.schema === 'daoli-trace-v1'
            ? `daoli-trace-v1 · ${last.summary?.total_steps ?? last.steps?.length ?? 0} steps · ${last.verdict} · Stratum ${last.stratum} · ${last.overall_certification}`
          : last.mode === 'guard'
            ? `${last.verdict} · Stratum ${last.stratum} · ${last.overall_certification}`
            : last.mode === 'rosetta'
              ? `Rosetta: ${last.match_count} / ${last.total_count} entries`
              : last.rust_verdict && last.wen_verdict
                ? `${last.verdict} · Dual-Mirror: ${last.agree ? 'AGREE' : 'MISMATCH'} (Rust=${last.rust_verdict.code} · Wen=${last.wen_verdict.code}) · ${last.goal_origin ?? 'elab'} · ${last.dcert_bytes ?? 0} B · ${last.overall_certification ?? 'NEVER_CERTIFIED_BY_FINITE_LOGS'}`
                : last.kernel
                  ? `${last.verdict} · Independent kernel: ${last.kernel.ok ? 'ACCEPTED' : 'REJECTED'}`
                  : (last.verdict ?? (last.ok ? 'Parsed and checked' : (last.error?.code ?? 'Checked')));
    $('#downloads').hidden = !(last.wasm || last.lean4 || last.certificate);
    $('#download-wasm').hidden = !last.wasm;
    $('#download-lean').hidden = !last.lean4;
    $('#download-cert').hidden = !last.certificate;
  };
  worker.onerror = (e) => { stop(e.message); };
  worker.postMessage({ id: 'kernel-info-boot', tab: 'kernel_info' });
}

function stop(message = 'Stopped. The worker has been reset.') {
  worker?.terminate();
  clearTimeout(timer);
  pending = 0;
  $('#run').disabled = false;
  $('#stop').hidden = true;
  status.textContent = message;
  startWorker();
}

function example() {
  if (active === 'referee') {
    const m = $('#referee-mode').value;
    if (m === 'guard') return JSON.stringify(v2GuardExample, null, 2);
    if (m === 'dcert') return JSON.stringify({ dcert: pendingDcertBin.dcertHex || '', goal: pendingDcertBin.goalHex || '', note: 'Click "Sample .dcert + .goal" or load/paste hex or base64.' }, null, 2);
  }
  if (active === 'rosetta') {
    return JSON.stringify({
      query: $('#rosetta-search').value,
      band: $('#rosetta-band').value,
      stratum: $('#rosetta-stratum').value,
    }, null, 2);
  }
  const cat = exampleCatalogFor(active);
  const value = cat ? (cat[$('#example').value] ?? examples[active]) : examples[active];
  return typeof value === 'string' ? value : JSON.stringify(value, null, 2);
}

function syncCompiler() {
  const selfHosted = $('#compiler').value === 'stage2';
  $('#engine').textContent = selfHosted ? 'wen-stage2.wasm (self-hosted)' : 'daoli-stage0.wasm';
  const picker = $('#example');
  const previous = picker.value;
  for (const option of picker.options) option.disabled = selfHosted && stage0OnlyExamples.has(option.value);
  if (selfHosted && stage0OnlyExamples.has(previous)) {
    picker.value = 'Finite closure check';
    if (source.value === stageExamples[previous]) source.value = stageExamples[picker.value];
  }
}

function select(tab) {
  clearTimeout(debounce);
  if (pending) stop();
  if (active) drafts.set(active, source.value);
  active = tab;
  last = null;
  document.querySelectorAll('[role=tab]').forEach((b) => {
    const selected = b.dataset.tab === tab;
    b.setAttribute('aria-selected', selected);
    b.tabIndex = selected ? 0 : -1;
  });
  $('#workbench').setAttribute('aria-labelledby', `tab-${tab}`);
  const [heading, description, engine, runLabel] = descriptions[tab];
  $('#heading').textContent = heading;
  $('#description').textContent = description;
  $('#engine').textContent = engine;
  $('#run').textContent = runLabel;
  populateExamples(tab);
  $('#compiler-label').hidden = tab !== 'stage0';
  if (tab === 'stage0') syncCompiler();
  $('#profile-label').hidden = tab !== 'stage0';
  $('#mode-label').hidden = tab !== 'referee';
  $('#surface-switcher').hidden = !(tab === 'elab' || tab === 'stage0');
  $('#source-label').textContent = (tab === 'elab' || tab === 'stage0')
    ? 'UNIFIED 文 3.0 SOURCE'
    : tab === 'cgg'
      ? 'CHINESE PROSE (Op 15) OR JSON WIRE (Op 12/13/14)'
      : tab === 'rosetta'
        ? 'ROSETTA FILTER QUERY JSON'
        : 'JSON REQUEST';
  syncRefereeSubControls();
  source.value = drafts.get(tab) ?? example();
  output.textContent = 'The result will appear here.';
  $('#summary').hidden = true;
  visual.hidden = true;
  $('#downloads').hidden = true;
  status.textContent = 'Ready';
  if (tab === 'rosetta') run();
}

async function run() {
  if (pending) return;
  let input;
  const effectiveTab = active === 'referee' ? $('#referee-mode').value : active;
  try {
    if (active === 'stage0') input = source.value;
    else if (active === 'elab') input = source.value.trimStart().startsWith('{') ? JSON.parse(source.value) : source.value;
    else if (active === 'cgg') input = source.value.trimStart().startsWith('{') ? JSON.parse(source.value) : source.value;
    else if (effectiveTab === 'dcert') {
      const trimmed = source.value.trim();
      if (trimmed.startsWith('{')) {
        const parsed = JSON.parse(trimmed);
        input = { ...parsed, budgets: { ...currentBudgets(), ...(parsed.budgets ?? {}) } };
      } else {
        const parts = trimmed.split(/\s*---\s*|\n+/).map((s) => s.trim()).filter(Boolean);
        input = {
          dcert: parts[0] ?? pendingDcertBin.dcertHex,
          goal: parts[1] ?? pendingDcertBin.goalHex,
          budgets: currentBudgets(),
        };
      }
    } else if (effectiveTab === 'guard') {
      const wasmMode = $('#guard-wasm-mode').value;
      const trimmed = source.value.trim();
      if (wasmMode === 'auto') {
        input = trimmed;
      } else {
        const parsed = JSON.parse(trimmed);
        input = { ...parsed, wasm_check: wasmMode };
      }
    } else if (active === 'rosetta') {
      input = {
        query: $('#rosetta-search').value,
        band: $('#rosetta-band').value,
        stratum: $('#rosetta-stratum').value,
      };
      source.value = JSON.stringify(input, null, 2);
    } else {
      input = JSON.parse(source.value);
    }
  } catch (e) {
    status.textContent = 'Input error';
    status.dataset.error = 'true';
    output.textContent = e.message;
    return;
  }
  last = null;
  $('#downloads').hidden = true;
  $('#summary').hidden = true;
  visual.hidden = true;
  status.textContent = 'Working locally…';
  status.dataset.error = 'false';
  $('#run').disabled = true;
  $('#stop').hidden = false;
  pending = ++nextId;
  worker.postMessage({
    id: pending,
    tab: effectiveTab,
    input,
    compiler: $('#compiler').value,
    profile: $('#profile').value,
    ...(effectiveTab === 'elab' ? { tamper: $('#elab-tamper')?.value ?? 'none' } : {}),
    ...(effectiveTab === 'cgg' && cggOverlayEntries.length ? { lexicon_overlay: { custom_entries: cggOverlayEntries } } : {}),
    ...(effectiveTab === 'cgg' && cggDisambiguationPin ? { disambiguation_pin: cggDisambiguationPin } : {}),
  });
  timer = setTimeout(() => stop('Time budget reached. Worker reset.'), 30000);
}

function projectSurface(targetSurface) {
  if (pending || !(active === 'elab' || active === 'stage0')) return;
  pending = ++nextId;
  worker.postMessage({ id: pending, tab: 'project', input: source.value, surface: targetSurface });
}

document.querySelectorAll('[role=tab]').forEach((b, i, all) => {
  b.onclick = () => select(b.dataset.tab);
  b.onkeydown = (e) => {
    if (e.key === 'ArrowRight' || e.key === 'ArrowLeft') {
      e.preventDefault();
      const j = (i + (e.key === 'ArrowRight' ? 1 : -1) + all.length) % all.length;
      all[j].focus();
      select(all[j].dataset.tab);
    }
  };
});

document.querySelectorAll('[data-surface]').forEach((btn) => {
  btn.onclick = () => projectSurface(btn.dataset.surface);
});

$('#primer-toggle').onclick = () => {
  const drawer = $('#primer-drawer');
  const open = drawer.hidden;
  drawer.hidden = !open;
  $('#primer-toggle').setAttribute('aria-expanded', String(open));
};

$('#compiler').onchange = () => {
  if (pending) stop();
  syncCompiler();
  last = null;
  $('#downloads').hidden = true;
  $('#summary').hidden = true;
  visual.hidden = true;
  output.textContent = 'The result will appear here.';
  status.textContent = 'Ready';
};

fetch('./dist/manifest.json').then((r) => (r.ok ? r.json() : {})).then((manifest) => {
  $('#compiler option[value="stage2"]').disabled = !manifest['wen-stage2'];
}).catch(() => {});

$('#run').onclick = run;
$('#stop').onclick = () => stop();
$('#reset').onclick = () => {
  if (active === 'elab' && $('#elab-tamper')) $('#elab-tamper').value = 'none';
  if (active === 'cgg') {
    cggOverlayEntries = [];
    cggDisambiguationPin = null;
    syncCggInteractiveControls();
  }
  source.value = example();
};
$('#example').onchange = () => {
  if (active === 'elab' && $('#elab-tamper')) $('#elab-tamper').value = 'none';
  if (active === 'cgg') {
    cggDisambiguationPin = null;
    syncCggInteractiveControls();
  }
  source.value = example();
};
$('#elab-tamper')?.addEventListener('change', () => {
  if (active === 'elab') run();
});
$('#elab-tamper-run')?.addEventListener('click', () => {
  if (active !== 'elab') return;
  const sel = $('#elab-tamper');
  if (sel && sel.value === 'none') sel.value = 'checksum';
  run();
});
$('#referee-mode').onchange = async () => {
  syncRefereeSubControls();
  const mode = $('#referee-mode').value;
  if (mode === 'audit') {
    source.value = JSON.stringify(await (await fetch('./audit-example.json')).json(), null, 2);
  } else if (mode === 'guard') {
    source.value = JSON.stringify(v2GuardExample, null, 2);
  } else if (mode === 'dcert') {
    source.value = JSON.stringify({ dcert: pendingDcertBin.dcertHex || '', goal: pendingDcertBin.goalHex || '', note: 'Click "Sample .dcert + .goal" or load/paste hex or base64.' }, null, 2);
  } else {
    source.value = JSON.stringify(examples.referee, null, 2);
  }
};

$('#dcert-sample').onclick = () => {
  if (pending) return;
  pending = ++nextId;
  status.textContent = 'Generating sample DCERT…';
  status.dataset.error = 'false';
  worker.postMessage({ id: pending, tab: 'dcert_sample' });
};

const bindBinaryFile = (inputSel, field) => {
  $(inputSel)?.addEventListener('change', async (ev) => {
    const file = ev.target.files?.[0];
    if (!file) return;
    const u8 = new Uint8Array(await file.arrayBuffer());
    pendingDcertBin[field] = toHex(u8);
    let current = {};
    try { if (source.value.trim().startsWith('{')) current = JSON.parse(source.value); } catch {}
    source.value = JSON.stringify({
      ...current,
      dcert: pendingDcertBin.dcertHex || current.dcert || '',
      goal: pendingDcertBin.goalHex || current.goal || '',
    }, null, 2);
  });
};
bindBinaryFile('#dcert-file', 'dcertHex');
bindBinaryFile('#goal-file', 'goalHex');

$('#guard-trace-sample')?.addEventListener('click', () => {
  const sample = traceExamples['Agent Guard · daoli-trace-v1 (5D StepLedger + 拓界)'];
  if (!sample) return;
  source.value = JSON.stringify(sample, null, 2);
  run();
});

$('#guard-file')?.addEventListener('change', async (ev) => {
  const file = ev.target.files?.[0];
  if (!file) return;
  source.value = await file.text();
  run();
});

for (const sel of ['#rosetta-search', '#rosetta-band', '#rosetta-stratum']) {
  $(sel)?.addEventListener('input', () => {
    clearTimeout(debounce);
    if (active === 'rosetta') debounce = setTimeout(run, 180);
  });
  $(sel)?.addEventListener('change', () => {
    if (active === 'rosetta') run();
  });
}

visual.addEventListener('daoli:dcert-export', (e) => {
  if (pending) return;
  pending = ++nextId;
  status.textContent = 'Exporting 0-axiom Lean 4 (Op 6)…';
  status.dataset.error = 'false';
  worker.postMessage({
    id: pending,
    tab: 'dcert_export',
    input: { dcert: e.detail?.certificate, budgets: e.detail?.budgets ?? currentBudgets() },
  });
});

visual.addEventListener('daoli:open-in-cgg', (e) => {
  const target = e.detail?.target;
  select('cgg');
  const cat = exampleCatalogFor('cgg');
  if (target && cat && target in cat) {
    $('#example').value = target;
    source.value = typeof cat[target] === 'string' ? cat[target] : JSON.stringify(cat[target], null, 2);
  } else if (typeof target === 'string' && target.trim()) {
    source.value = target;
  }
  run();
});

visual.addEventListener('daoli:cgg-replay-trace', (e) => {
  if (pending) return;
  const txt = e.detail?.text ?? source.value;
  if (!String(txt || '').trim()) return;
  pending = ++nextId;
  status.textContent = 'Replaying 语 → daoli-trace-v1 → Op 14…';
  status.dataset.error = 'false';
  $('#run').disabled = true;
  $('#stop').hidden = false;
  worker.postMessage({
    id: pending,
    tab: 'yu_trace',
    input: { text: String(txt).trim(), replay_trace: true },
  });
  timer = setTimeout(() => stop('Time budget reached. Worker reset.'), 30000);
});

visual.addEventListener('daoli:cgg-lower-reading', (e) => {
  if (!e.detail?.ast) return;
  select('cgg');
  cggDisambiguationPin = null;
  syncCggInteractiveControls();
  source.value = JSON.stringify({
    kind: 'cgg-wall3-v1',
    schema_version: 'cgg-wall3-v1',
    stratum: e.detail.stratum ?? 'S1',
    ast: e.detail.ast,
  }, null, 2);
  run();
});

visual.addEventListener('daoli:cgg-apply-overlay', (e) => {
  const entries = Array.isArray(e.detail?.entries) ? e.detail.entries : [];
  if (!entries.length) return;
  try {
    upsertCggOverlayEntries(entries);
  } catch (err) {
    status.dataset.error = 'true';
    status.textContent = 'Overlay rejected';
    output.textContent = String(err.message ?? err);
    return;
  }
  run();
});

visual.addEventListener('daoli:cgg-materialize-wen', (e) => {
  const entries = Array.isArray(e.detail?.entries) && e.detail.entries.length ? e.detail.entries : cggOverlayEntries;
  if (!entries.length) return;
  try {
    materializeCggEntriesToEditor(entries);
  } catch (err) {
    status.dataset.error = 'true';
    status.textContent = 'Materialize rejected';
    output.textContent = String(err.message ?? err);
    return;
  }
  run();
});

visual.addEventListener('daoli:cgg-clear-overlay', () => {
  cggOverlayEntries = [];
  cggDisambiguationPin = null;
  syncCggInteractiveControls();
  run();
});

visual.addEventListener('daoli:cgg-pin-reading', (e) => {
  const hash = typeof e.detail?.ast_hash === 'string' && e.detail.ast_hash.trim() ? e.detail.ast_hash.trim() : null;
  cggDisambiguationPin = hash ? { ast_hash: hash } : null;
  syncCggInteractiveControls();
  run();
});

$('#cgg-materialize-wen')?.addEventListener('click', () => {
  if (!cggOverlayEntries.length) return;
  try {
    materializeCggEntriesToEditor(cggOverlayEntries);
  } catch (err) {
    status.dataset.error = 'true';
    status.textContent = 'Materialize rejected';
    output.textContent = String(err.message ?? err);
    return;
  }
  run();
});

$('#cgg-clear-overlay')?.addEventListener('click', () => {
  cggOverlayEntries = [];
  cggDisambiguationPin = null;
  syncCggInteractiveControls();
  run();
});

$('#cgg-clear-pin')?.addEventListener('click', () => {
  cggDisambiguationPin = null;
  syncCggInteractiveControls();
  run();
});

source.addEventListener('input', () => {
  clearTimeout(debounce);
  if (active === 'cgg' && cggDisambiguationPin) {
    cggDisambiguationPin = null;
    syncCggInteractiveControls();
  }
  if (active === 'surface') debounce = setTimeout(run, 450);
});
source.addEventListener('keydown', (e) => {
  if ((e.metaKey || e.ctrlKey) && e.key === 'Enter') {
    e.preventDefault();
    run();
  }
});

function download(data, name, type) {
  const url = URL.createObjectURL(new Blob([data], { type }));
  const a = document.createElement('a');
  a.href = url;
  a.download = name;
  a.click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
}

$('#download-wasm').onclick = () => last?.wasm && download(last.wasm, 'wen-module.wasm', 'application/wasm');
$('#download-lean').onclick = () => last?.lean4 && download(last.lean4, 'proof_export.lean', 'text/plain');
$('#download-cert').onclick = () => last?.certificate && download(new Uint8Array(last.certificate), 'proof_bundle.dcert', 'application/octet-stream');

startWorker();
select('elab');
