import { examples, stageExamples, stage0OnlyExamples, elabExamples, smtExamples, cggExamples } from './examples.mjs';
import { renderVisual } from './viz.mjs';

const $ = (s) => document.querySelector(s);
const source = $('#source');
const output = $('#output');
const status = $('#status');
const visual = $('#visual');

const descriptions = {
  elab: ['Unified 文 1.0 Proof & Dual Referee', 'Elaborate tactics in daoli-elab (incl. M5.3 引 modules, 构/类/例, 算/化/得/链), replay the DCERT independently in frozen daoli-kernel, and export 0-axiom Lean 4. A JSON { entry, modules } envelope compiles a multi-module 引 DAG.', 'daoli-elab + daoli-kernel WASM', 'Prove & verify'],
  cgg: ['Chinese semantics & unfolding invariants, checked in the kernel', 'Send a cgg-wall3-v1 SemExpr wire (Op 12), VerbSchema spec (Op 13), or UnfoldingState/Coupling trajectory (Op 14) to daoli-cgg: Firewall 2, Rule 2 依然未知, [U] isolation, 4 Seeing the Way unfolding theorems (thm_unfolding_step, thm_uncoupled_invariance, thm_conditional_non_disturbance, thm_open_future_or_capture), Wall 4 delegate, and 0-axiom Lean 4 export.', 'daoli-cgg.wasm (+ daoli-kernel)', 'Check in kernel'],
  surface: ['One expression, three surfaces', 'Parse, type-check and print through the live core.', 'daoli-core.wasm', 'Check expression'],
  referee: ['A witness, checked independently', 'Find a finite closure violation, then replay its certificate in the separate kernel.', 'core + kernel WASM', 'Find & verify'],
  smt: ['Exact-Rational Symbolic SMT', 'Solve QF_LRA + Bool + EUF or unbounded PRC3 projection-loss audits with zero floating-point math.', 'daoli-smt.wasm', 'Solve / audit'],
  monitor: ['What observation can refute', 'Monitor the four FB4 observables, or submit a Target C run/monitor request.', 'daoli-core.wasm', 'Run monitor'],
  stage0: ['From 文 to executable WASM', 'Inspect relevance and taint, then compile, instantiate and execute via Stage 0 or self-hosted Stage 2.', 'daoli-stage0.wasm', 'Compile & run'],
};

let worker;
let nextId = 0;
let active = 'elab';
let last = null;
let pending = 0;
let timer;
let debounce;
const drafts = new Map();

function exampleCatalogFor(tab) {
  if (tab === 'elab') return elabExamples;
  if (tab === 'smt') return smtExamples;
  if (tab === 'cgg') return cggExamples;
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

function startWorker() {
  worker = new Worker(new URL('./worker.mjs', import.meta.url), { type: 'module' });
  worker.onmessage = ({ data }) => {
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
    const isErr = !data.ok || Boolean(data.result?.error) || ((active === 'elab' || active === 'cgg') && !data.result?.ok);
    status.dataset.error = String(isErr);
    status.textContent = isErr ? 'Rejected / Error' : 'Complete';
    if (!data.ok) {
      output.textContent = data.error;
      visual.hidden = true;
      return;
    }
    last = data.result;
    const shown = { ...last };
    delete shown.wasm;
    delete shown.certificate;
    delete shown.goal;
    delete shown.input_snapshot;
    delete shown.cache;
    output.textContent = JSON.stringify(shown, null, 2);
    renderVisual(visual, active, last);
    $('#summary').hidden = false;
    $('#summary').textContent =
      last.result !== undefined
        ? `Result: ${last.result} · ${last.byteLength.toLocaleString()} bytes · 0 imports (${last.compiler})`
        : active === 'cgg'
          ? [
              `Op ${last.cgg_op}`,
              last.verdict,
              last.open_future_branch ?? last.branch ?? last.trajectory_branch ?? null,
              last.disturbance_branch ?? last.disturbance_status ?? last.coupling_status ?? null,
              `kernel_verified: ${Boolean(last.kernel_verified)}`,
              last.lean4 ? 'Lean 4 ready' : null,
              last.overall_certification,
            ].filter(Boolean).join(' · ')
        : last.kernel
          ? `${last.verdict} · Independent kernel: ${last.kernel.ok ? 'ACCEPTED' : 'REJECTED'}`
          : (last.verdict ?? (last.ok ? 'Parsed and checked' : (last.error?.code ?? 'Checked')));
    $('#downloads').hidden = !(last.wasm || last.lean4 || last.certificate);
    $('#download-wasm').hidden = !last.wasm;
    $('#download-lean').hidden = !last.lean4;
    $('#download-cert').hidden = !last.certificate;
  };
  worker.onerror = (e) => { stop(e.message); };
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
  drafts.set(active, source.value);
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
  $('#source-label').textContent = (tab === 'elab' || tab === 'stage0') ? 'UNIFIED 文 1.0 SOURCE' : 'JSON REQUEST';
  source.value = drafts.get(tab) ?? example();
  output.textContent = 'The result will appear here.';
  $('#summary').hidden = true;
  visual.hidden = true;
  $('#downloads').hidden = true;
  status.textContent = 'Ready';
}

async function run() {
  if (pending) return;
  let input;
  try {
    if (active === 'stage0') input = source.value;
    // elab: 文 source text, or a JSON `{ entry, modules }` multi-module 引 envelope.
    else if (active === 'elab') input = source.value.trimStart().startsWith('{') ? JSON.parse(source.value) : source.value;
    else input = JSON.parse(source.value);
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
    tab: active === 'referee' ? $('#referee-mode').value : active,
    input,
    compiler: $('#compiler').value,
    profile: $('#profile').value,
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
$('#reset').onclick = () => { source.value = example(); };
$('#example').onchange = () => { source.value = example(); };
$('#referee-mode').onchange = async () => {
  source.value = $('#referee-mode').value === 'audit'
    ? JSON.stringify(await (await fetch('./audit-example.json')).json(), null, 2)
    : JSON.stringify(examples.referee, null, 2);
};

source.addEventListener('input', () => {
  clearTimeout(debounce);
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
