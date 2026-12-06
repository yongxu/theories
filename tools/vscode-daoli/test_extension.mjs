import assert from 'node:assert/strict';
import { existsSync, readFileSync, mkdtempSync, writeFileSync, rmSync } from 'node:fs';
import Module from 'node:module';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const commands = new Map();
const messages = [];
const outputLines = [];
const insertedEdits = [];
const webviewPanels = [];

const vscodeMock = {
  DiagnosticSeverity: { Error: 0, Warning: 1, Information: 2, Hint: 3 },
  SymbolKind: { Variable: 12 },
  ViewColumn: { Beside: 2 },
  Range: class Range {
    constructor(start, end) { this.start = start; this.end = end; }
    contains() { return true; }
  },
  Position: class Position {
    constructor(line, character) { this.line = line; this.character = character; }
  },
  MarkdownString: class MarkdownString {
    appendMarkdown() {}
    appendText() {}
    appendCodeblock() {}
  },
  DocumentSymbol: class DocumentSymbol {
    constructor(name, detail, kind, range, selectionRange) {
      this.name = name; this.detail = detail; this.kind = kind;
      this.range = range; this.selectionRange = selectionRange; this.children = [];
    }
  },
  Diagnostic: class Diagnostic {
    constructor(range, message, severity) { this.range = range; this.message = message; this.severity = severity; }
  },
  Hover: class Hover {
    constructor(contents, range) { this.contents = contents; this.range = range; }
  },
  Uri: {
    parse: (s) => ({ toString: () => s, scheme: 'file', fsPath: s }),
  },
  window: {
    activeTextEditor: null,
    createOutputChannel: () => ({
      appendLine: (line) => outputLines.push(line),
      show: () => {},
      dispose: () => {},
    }),
    showInformationMessage: async (msg, ...btns) => {
      messages.push({ level: 'info', msg });
      return btns.includes('Insert 读 (U) skeleton') ? 'Insert 读 (U) skeleton' : btns[0];
    },
    showWarningMessage: async (msg) => { messages.push({ level: 'warn', msg }); },
    setStatusBarMessage: () => {},
    showQuickPick: async (items) => items[0],
    showOpenDialog: async () => null,
    showInputBox: async () => '外推则坠。',
    createWebviewPanel: (viewType, title, showOptions, options) => {
      const panel = {
        viewType,
        title,
        showOptions,
        options,
        webview: { cspSource: 'vscode-webview:', html: '' },
      };
      webviewPanels.push(panel);
      return panel;
    },
  },
  workspace: {
    workspaceFolders: [{ uri: { fsPath: REPO_ROOT, toString: () => `file://${REPO_ROOT}` } }],
    textDocuments: [],
    getConfiguration: () => ({
      get: (k, defVal) => {
        if (k === 'enableLsp') return false;
        if (k === 'nodePath') return process.execPath;
        return defVal;
      },
    }),
    onDidOpenTextDocument: () => ({ dispose: () => {} }),
    onDidChangeTextDocument: () => ({ dispose: () => {} }),
    onDidCloseTextDocument: () => ({ dispose: () => {} }),
    onDidChangeConfiguration: () => ({ dispose: () => {} }),
  },
  languages: {
    createDiagnosticCollection: () => ({ set: () => {}, delete: () => {}, clear: () => {}, dispose: () => {} }),
    registerHoverProvider: () => ({ dispose: () => {} }),
    registerDocumentSymbolProvider: () => ({ dispose: () => {} }),
  },
  commands: {
    registerCommand: (name, fn) => {
      commands.set(name, fn);
      return { dispose: () => commands.delete(name) };
    },
  },
};

const origLoad = Module._load;
Module._load = function (request, parent, isMain) {
  if (request === 'vscode') return vscodeMock;
  return origLoad.apply(this, arguments);
};

const ext = await import('./extension.js');

test('package.json 0.3.0 preserves .wen only and does not claim .lean', () => {
  const pkg = JSON.parse(readFileSync(path.join(__dirname, 'package.json'), 'utf8'));
  assert.equal(pkg.version, '0.3.0');
  const exts = pkg.contributes.languages.flatMap((l) => l.extensions);
  assert.deepEqual(exts, ['.wen', '.daoli', '.dl']);
  assert.ok(!exts.includes('.lean'));
  const cmds = new Set(pkg.contributes.commands.map((c) => c.command));
  assert.ok(cmds.has('daoli.parseYuAtCursor'));
  assert.ok(cmds.has('daoli.verifyDcertFile'));
  assert.ok(cmds.has('daoli.lookupRosetta'));
  assert.ok(cmds.has('daoli.inspectTraceLineage'));
});

test('extension activates, runs Rosetta lookup, Parse Yu fallback, and Verify .dcert via daoli-kernel op 5', async () => {
  const subs = [];
  ext.activate({ subscriptions: subs });
  assert.ok(commands.has('daoli.parseYuAtCursor'));
  assert.ok(commands.has('daoli.verifyDcertFile'));
  assert.ok(commands.has('daoli.lookupRosetta'));
  assert.ok(commands.has('daoli.inspectTraceLineage'));

  // Mock active .lean editor
  vscodeMock.window.activeTextEditor = {
    selection: { isEmpty: false, active: new vscodeMock.Position(0, 0) },
    document: {
      languageId: 'lean4',
      uri: { scheme: 'file', fsPath: path.join(REPO_ROOT, 'dummy.lean') },
      getText: () => '外推则坠。',
      lineAt: () => ({ text: '-- 外推则坠。' }),
      getWordRangeAtPosition: () => null,
    },
    edit: async (cb) => {
      cb({ insert: (_pos, txt) => insertedEdits.push(txt) });
      return true;
    },
  };

  // 1. Lookup Rosetta offline
  await commands.get('daoli.lookupRosetta')();
  assert.ok(outputLines.some((l) => l.includes('见道 道理 Rosetta Lookup')));

  // 2. Parse Yu at cursor (gracefully handles missing CGG WASM or missing Op 15 & inserts 读 skeleton)
  await commands.get('daoli.parseYuAtCursor')();
  assert.ok(outputLines.some((l) => l.includes('见道 Parse 中文 语 (Op 15)')));
  assert.ok(insertedEdits.some((s) => s.includes('读 r_reading')));

  // 3. Verify .dcert via persistent daoli_host.mjs + daoli-kernel v1.1 op 5
  const tmpDir = mkdtempSync(path.join(os.tmpdir(), 'vscode-daoli-dcert-'));
  try {
    const { buildDcertPair } = await import('../lean_to_dcert/encode.mjs');
    const miniDump = {
      goal_source: 'lean-exported',
      decls: [
        {
          name: 'Mini.idProp',
          kind: 'def',
          declared_stratum: 'S1',
          level_params: 0,
          eff_params: 0,
          transparent: false,
          totality: 'Total',
          deps: [],
          ty: ['pi', ['sort', ['zero']], ['sort', ['zero']]],
          val: ['lam', ['sort', ['zero']], ['var', 0]],
        },
      ],
    };
    const pair = buildDcertPair(miniDump, 'Mini.idProp');
    const certPath = path.join(tmpDir, 'mini.dcert');
    const goalPath = path.join(tmpDir, 'mini.goal.dcert');
    writeFileSync(certPath, pair.certBytes);
    writeFileSync(goalPath, pair.goalBytes);

    vscodeMock.window.activeTextEditor = {
      selection: { isEmpty: true, active: new vscodeMock.Position(0, 0) },
      document: { uri: { scheme: 'file', fsPath: certPath } },
    };
    await commands.get('daoli.verifyDcertFile')();
    const hasKernelWasm =
      existsSync(path.join(REPO_ROOT, 'daoli-wasm/target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm')) ||
      existsSync(path.join(REPO_ROOT, 'daoli-wasm/web/dist/daoli_kernel_wasm.wasm'));
    if (hasKernelWasm) {
      assert.ok(messages.some((m) => m.level === 'info' && m.msg.includes('见道 DCERT Verified')));
    } else {
      assert.ok(messages.some((m) => m.level === 'warn' && m.msg.includes('见道 DCERT verification failed')));
    }

    // 4. Inspect StepLedger (行迹) Trace Lineage from a daoli-trace-v1 JSON file
    const { traceExamples } = await import('../../daoli-wasm/web/examples.mjs');
    const traceJsonPath = path.join(tmpDir, 'agent_guard_trace.json');
    writeFileSync(traceJsonPath, JSON.stringify(traceExamples['Agent Guard · daoli-trace-v1 (5D StepLedger + 拓界)'], null, 2));
    vscodeMock.window.activeTextEditor = {
      selection: { isEmpty: true, active: new vscodeMock.Position(0, 0) },
      document: { uri: { scheme: 'file', fsPath: traceJsonPath } },
    };
    const traceOut = await commands.get('daoli.inspectTraceLineage')();
    assert.equal(traceOut.schema, 'daoli-trace-v1');
    const joinedOut = outputLines.join('\n');
    assert.match(joinedOut, /见道 StepLedger \(行迹\) Trace Lineage/);
    assert.match(joinedOut, /NEVER_CERTIFIED_BY_FINITE_LOGS/);
    assert.match(joinedOut, /界外: 依然未知/);
    assert.match(joinedOut, /\[Dim 1 Fiber\/LossLedger\]/);
    assert.match(joinedOut, /\[Dim 3 χ_t\/SupportFlow\/AG EF\]/);
    assert.match(joinedOut, /\[Dim 5 界外\/Ker\(π_model\)->拓界\].*拓界_INTERFACE_WIDENING/);
    assert.ok(webviewPanels.length >= 1);
    const html = webviewPanels[webviewPanels.length - 1].webview.html;
    assert.match(html, /Content-Security-Policy" content="default-src 'none';/);
    assert.doesNotMatch(html, /<script/i);
    assert.doesNotMatch(html, /https?:\/\//i);
    assert.match(html, /NEVER_CERTIFIED_BY_FINITE_LOGS/);
    assert.match(html, /界体 ObservableObject: agent_guard_object/);
    assert.match(html, /shengsheng_open \[S3\].*lean_anchors: \[\]/);
    assert.match(html, /widening=拓界_INTERFACE_WIDENING/);

    // Float rejection check for inspectTraceLineage
    const floatTracePath = path.join(tmpDir, 'bad_float_trace.json');
    writeFileSync(floatTracePath, '{"schema":"daoli-trace-v1","reserve":0.5}');
    vscodeMock.window.activeTextEditor = {
      selection: { isEmpty: true, active: new vscodeMock.Position(0, 0) },
      document: { uri: { scheme: 'file', fsPath: floatTracePath } },
    };
    const rejectedTrace = await commands.get('daoli.inspectTraceLineage')();
    assert.equal(rejectedTrace, null);
    assert.ok(messages.some((m) => m.level === 'warn' && m.msg.includes('COMPILE_ERROR:FLOAT_FORBIDDEN')));
  } finally {
    rmSync(tmpDir, { recursive: true, force: true });
    await ext.deactivate();
  }
});
