// Headless Node E2E & Static Security/SLA Verification for `seed_workbench.mjs`.
// Run under Node 23: `node --no-maglev wen/tests/test_seed_workbench.mjs`
import assert from 'node:assert/strict';
import { existsSync, readFileSync } from 'node:fs';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import {
  advanceWalkLoop,
  createWasmClient,
  createWorkbenchController,
} from '../web/seed_workbench.mjs';

const THIS_DIR = path.dirname(fileURLToPath(import.meta.url));
const WEN_DIR = path.resolve(THIS_DIR, '..');
const WEB_DIR = path.join(WEN_DIR, 'web');

const BANNED_STORY_WORDS = [
  '\u821f', '\u8231', '\u706f\u6cb9', '\u5b98\u7c3f', '\u4e09\u4ead', '\u6668\u949f',
  '\u84ec\u8349', '\u5d16\u677e', '\u9676\u7897', '\u6728\u74e2', '\u77f3\u96d5\u9e1f',
  '\u53e4\u677e', '\u98de\u9e1f', '\u6298\u7ffc\u9e1f', '\u5747\u503c\u63a9\u76d6',
  '\u83ab\u6bd4\u4e4c\u65af', '\u626d\u66f2\u56fe\u518c', '\u9e21\u9e23',
  '\u65e5\u51fa', '\u5b88\u682a', '\u4f01\u9e45', '\u94c1\u7d22',
];
const BANNED_HOME_PREFIX = ['/', 'Users', '/'].join('');

const SEED_WASM_CANDIDATES = [
  path.join(WEB_DIR, 'dist/daoli_seed_wasm.wasm'),
  path.join(WEN_DIR, 'target/wasm32-unknown-unknown/release/daoli_seed_wasm.wasm'),
];

function runStaticSecurityChecks() {
  const html = readFileSync(path.join(WEB_DIR, 'seed_workbench.html'), 'utf8');
  const css = readFileSync(path.join(WEB_DIR, 'seed_workbench.css'), 'utf8');
  const mjs = readFileSync(path.join(WEB_DIR, 'seed_workbench.mjs'), 'utf8');

  assert.ok(html.includes("default-src 'self'"), 'CSP missing default-src self');
  assert.ok(html.includes("script-src 'self' 'wasm-unsafe-eval'"), 'CSP missing wasm-unsafe-eval');
  assert.ok(html.includes("style-src 'self'"), 'CSP missing style-src self');
  assert.ok(html.includes("object-src 'none'"), 'CSP missing object-src none');
  assert.ok(html.includes("base-uri 'none'"), 'CSP missing base-uri none');

  for (const [name, content] of [['html', html], ['css', css], ['mjs', mjs]]) {
    assert.ok(!content.includes(BANNED_HOME_PREFIX), `${name} contains home path prefix`);
    for (const w of BANNED_STORY_WORDS) {
      assert.ok(!content.includes(w), `${name} contains banned story word '${w}'`);
    }
    const stripped = content.replace(/http:\/\/www\.w3\.org\/2000\/svg/g, '');
    assert.ok(!/https?:\/\//i.test(stripped), `${name} contains external HTTP/HTTPS URL`);
  }

  assert.ok(!/\binnerHTML\b|\bouterHTML\b|insertAdjacentHTML|document\.write/.test(mjs), 'Forbidden DOM HTML injection API in seed_workbench.mjs');
  assert.ok(!/\bstyle\s*=/.test(html), 'Inline style= forbidden in seed_workbench.html');
  assert.ok(!/\.style\b|setAttribute\s*\(\s*['"]style['"]/.test(mjs), 'Inline style forbidden in seed_workbench.mjs');
  console.log('PASS Seed Workbench static CSP, zero-URL, zero-innerHTML, zero-style, zero-story-word checks');
}

function createMockDocument() {
  const registry = new Map();
  const makeNode = (tag) => {
    const node = {
      tagName: tag.toUpperCase(),
      attrs: {},
      children: [],
      textContent: '',
      value: '',
      checked: false,
      hidden: false,
      listeners: {},
      className: '',
      setAttribute(k, v) {
        this.attrs[k] = String(v);
        if (k === 'id') registry.set(String(v), this);
        if (k === 'class') this.className = String(v);
      },
      getAttribute(k) {
        return this.attrs[k] ?? null;
      },
      append(...kids) {
        this.children.push(...kids);
      },
      replaceChildren(...kids) {
        this.children = [...kids];
      },
      addEventListener(ev, cb) {
        (this.listeners[ev] ??= []).push(cb);
      },
      dispatch(ev, eventObj = {}) {
        for (const cb of this.listeners[ev] ?? []) {
          cb({ target: this, ...eventObj });
        }
      },
    };
    return node;
  };
  const ids = [
    'lw-mode-single', 'lw-mode-analogy', 'lw-mode-draft', 'lw-zoom-slider', 'lw-zoom-label',
    'lw-badge-verdict', 'lw-badge-stratum', 'lw-badge-trust', 'lw-live-defs', 'lw-shift-toggle',
    'lw-s2-guards', 'lw-run-btn', 'lw-clear-btn', 'lw-status', 'lw-source', 'lw-source-b',
    'lw-source-b-col', 'lw-editor-wrap', 'lw-clause-badges', 'lw-microscope', 'lw-unfold-dag',
    'lw-token-diff', 'lw-witness-panel', 'lw-analogy-card', 'lw-analogy-panel', 'lw-draft-card',
    'lw-draft-panel', 'lw-export-lean', 'lw-export-wen', 'lw-export-out',
  ];
  for (const id of ids) {
    const n = makeNode(id.includes('source') && !id.includes('col') ? 'textarea' : 'div');
    n.setAttribute('id', id);
  }
  return {
    createElement: (tag) => makeNode(tag),
    createElementNS: (_ns, tag) => makeNode(tag),
    getElementById: (id) => registry.get(id) ?? null,
    collectText(node) {
      return [node?.textContent ?? '', ...(node?.children ?? []).map((c) => this.collectText(c))].join('\n');
    },
  };
}

function runMockControllerE2E() {
  const doc = createMockDocument();
  const opCalls = [];
  const mockCallOp = (op, payload) => {
    opCalls.push({ op, payload });
    if (op === 1) {
      return {
        epistemic_status: payload.simulate_shift ? '\u7f3a' : '\u22a5',
        stratum: payload.simulate_shift ? 'S2' : 'S1',
        sealable_to_dcert: false,
        defined_symbols: [{ glyph: '\u6b66', rank: 2, stratum: 'S1' }],
        s2_guards: [{ glyph: '\u6682\u4e34', horizon: '\u7678' }],
        def_env: { '\u6b66': { rank: 2, stratum: 'S1' } },
        clause_badges: [{ epistemic_status: '\u5b9a', label: '\u5b9a\u00b7S1' }],
        witness: {
          kind: 'holonomy_cycle',
          cycle_nodes: ['p0', 'p1', 'p2'],
          edges: [{ twisted: false }, { twisted: false }, { twisted: true }],
          twisted: true,
        },
      };
    }
    if (op === 8) {
      return {
        schema: 'wen-step-trace-v1',
        steps: [
          { token_idx: 0, glyph: '\u6b62', op_rank: 1, stratum: 'S1', delta_info: 'PRESERVE', delta_fiber: {}, ledger_diff: {}, verdict_after: 'DingV' },
          { token_idx: 3, glyph: '\u6b66', op_rank: 2, stratum: 'S1', delta_info: 'PRESERVE', delta_fiber: {}, ledger_diff: {}, verdict_after: 'DingV' },
          { token_idx: 12, glyph: '\u52a8', op_rank: 0, stratum: 'S1', delta_info: 'FALSIFY', delta_fiber: { conflict: true }, ledger_diff: {}, verdict_after: 'FalseV' },
        ],
      };
    }
    if (op === 9) {
      return {
        nodes: [
          { id: 'n1', glyph: payload.glyph, rank: 2, stratum: 'S1' },
          { id: 'n0', glyph: '\u6b62', rank: Number(payload.target_rank ?? 0), stratum: 'S1', shared_ref: 1 },
        ],
        s2_guard_stops: payload.simulate_shift ? [{ glyph: '\u6682\u4e34', horizon: '\u7678', invalidated_by: 'shift' }] : [],
      };
    }
    if (op === 4) {
      return {
        epistemic_status: '\u22a5',
        stratum: 'S1',
        analogy_report: {
          quotient_kernel: [],
          equivariant_map: { a: 'b' },
          ambient_sidechannels: ['b_extra'],
          torn_fibers: ['TEAR_AMBIENT_SIDECHANNEL'],
        },
      };
    }
    if (op === 2) {
      return {
        epistemic_status: '\u7f3a',
        stratum: 'S2',
        trust_badge: 'S2_UNTRUSTED_SKETCH',
        sealable_to_dcert: false,
        never_certified_by_finite_logs: true,
        dropped_terms: ['meta_tone'],
        draft_wen: '\u6b62\u6208\u4e3a\u6b66\u3002',
      };
    }
    return {};
  };

  const ctrl = createWorkbenchController({ doc, callOp: mockCallOp });
  ctrl.bindEvents();
  doc.getElementById('lw-source').value = '\u6b62\u6208\u4e3a\u6b66\u3002';
  doc.getElementById('lw-run-btn').dispatch('click');

  assert.equal(doc.getElementById('lw-microscope').children.length, 3);
  doc.getElementById('lw-microscope').children[2].dispatch('click');
  assert.ok(doc.getElementById('lw-token-diff').textContent.includes('FALSIFY'));

  // Zoom slider L5 -> L0
  doc.getElementById('lw-zoom-slider').value = '0';
  doc.getElementById('lw-zoom-slider').dispatch('input');
  assert.equal(doc.getElementById('lw-zoom-label').textContent, 'L0');
  assert.ok(doc.collectText(doc.getElementById('lw-unfold-dag')).includes('L0'));

  // Simulate S2 shift toggle
  doc.getElementById('lw-shift-toggle').checked = true;
  doc.getElementById('lw-shift-toggle').dispatch('change');
  assert.equal(doc.getElementById('lw-badge-verdict').textContent, '\u7f3a');
  assert.ok(doc.collectText(doc.getElementById('lw-unfold-dag')).includes('S2'));

  // Walk loop holonomy SVG
  const hol = { edges: [{ twisted: false }, { twisted: false }, { twisted: true }], twisted: true };
  let ws = advanceWalkLoop(hol, -1);
  assert.equal(ws.status, '\u22a4');
  ws = advanceWalkLoop(hol, 2);
  assert.equal(ws.status, '\u22a5');

  // Analogy mode
  doc.getElementById('lw-mode-analogy').dispatch('click');
  doc.getElementById('lw-run-btn').dispatch('click');
  assert.ok(doc.collectText(doc.getElementById('lw-analogy-panel')).includes('TEAR_AMBIENT_SIDECHANNEL'));

  // Draft bridge mode + human adoption
  doc.getElementById('lw-mode-draft').dispatch('click');
  doc.getElementById('lw-run-btn').dispatch('click');
  assert.ok(doc.collectText(doc.getElementById('lw-draft-panel')).includes('S2_UNTRUSTED_SKETCH'));
  const adoptBtn = doc.getElementById('lw-draft-panel').children.find((c) => c.getAttribute?.('data-action') === 'adopt-draft');
  assert.ok(adoptBtn, 'Adopt button should be rendered');
  adoptBtn.dispatch('click');
  assert.equal(ctrl.state.mode, 'single');

  assert.ok(opCalls.some((c) => c.op === 1));
  assert.ok(opCalls.some((c) => c.op === 2));
  assert.ok(opCalls.some((c) => c.op === 4));
  assert.ok(opCalls.some((c) => c.op === 8));
  assert.ok(opCalls.some((c) => c.op === 9));
  console.log('PASS Seed Workbench headless controller E2E (Ops 1/2/4/8/9, zoom, S2 shift, walk-loop, draft adopt)');
}

function p99(samples) {
  const sorted = [...samples].sort((a, b) => a - b);
  return sorted[Math.min(sorted.length - 1, Math.floor(sorted.length * 0.99))];
}

async function runLiveWasmAndSla(wasmPath) {
  const bytes = new Uint8Array(readFileSync(wasmPath));
  const callOp = await createWasmClient(bytes);
  const doc = createMockDocument();
  const ctrl = createWorkbenchController({ doc, callOp });
  ctrl.bindEvents();

  const sampleText = '\u6b62\u6208\u4e3a\u6b66\u3002\u4eca\u65e2\u65bd\u6b66\u4e8e\u6208\u9053\u800c\u590d\u4f7f\u6208\u9053\u52a8\u79fb\uff0c\u95ee\u5408\u4e8e\u6b66\u4e4e\uff1f';
  const longText = sampleText.repeat(18); // ~432 chars <= 500 chars
  doc.getElementById('lw-source').value = sampleText;
  ctrl.runCurrent();

  // Warm-up
  for (let i = 0; i < 5; i += 1) {
    callOp(8, { source: longText });
    callOp(9, { glyph: '\u6b66', target_rank: 0 });
  }

  const op8Times = [];
  const op9Times = [];
  for (let i = 0; i < 50; i += 1) {
    const t0 = performance.now();
    callOp(8, { source: longText });
    op8Times.push(performance.now() - t0);

    const t1 = performance.now();
    callOp(9, { glyph: '\u6b66', target_rank: i % 6 });
    op9Times.push(performance.now() - t1);
  }
  const op8P99 = p99(op8Times);
  const op9P99 = p99(op9Times);
  assert.ok(op8P99 <= 50, `SLA violation: op 8 p99=${op8P99.toFixed(2)} ms > 50 ms`);
  assert.ok(op9P99 <= 8, `SLA violation: op 9 p99=${op9P99.toFixed(2)} ms > 8 ms`);
  console.log(`PASS Seed Workbench live WASM & SLA: op8 p99=${op8P99.toFixed(2)} ms (<=50), op9 p99=${op9P99.toFixed(2)} ms (<=8)`);
}

async function main() {
  runStaticSecurityChecks();
  runMockControllerE2E();
  const wasmPath = SEED_WASM_CANDIDATES.find((p) => existsSync(p));
  if (!wasmPath) {
    console.log('NOTE: daoli_seed_wasm.wasm not yet built; static CSP & mock controller E2E PASSED (live SLA check deferred to Wave 2)');
    return;
  }
  await runLiveWasmAndSla(wasmPath);
}

main().catch((err) => {
  console.error(err?.stack ?? String(err));
  process.exitCode = 1;
});
