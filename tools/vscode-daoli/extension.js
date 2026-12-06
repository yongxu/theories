'use strict';
// Seeing the Way · 见道 — local VS Code client (`0.3.0`) for `daoli lsp --stdio`
// plus non-conflicting `.lean` sidekick commands wired to persistent `daoli_host.mjs`
// and offline `spec/dist/hover_docs.json`.
// Zero npm dependencies: only built-in `vscode`, `child_process`, `fs`, and `path`.
// NEVER overrides `leanprover.lean4` on `.lean` files.

const vscode = require('vscode');
const childProcess = require('child_process');
const crypto = require('crypto');
const fs = require('fs');
const path = require('path');

const THREE_REGISTER_HEADER = '[理 ⊢ Model Only] | [验 ⊭ Not World / Not Reading] | [独 ⊭ No Ought]';

const LANGUAGE_ID = 'daoli';
const REQUEST_TIMEOUT_MS = 30000;
const SHUTDOWN_TIMEOUT_MS = 2000;
const HEADER_SEPARATOR = Buffer.from('\r\n\r\n', 'ascii');
const PINNED_NODE = '/opt/homebrew/Cellar/node/23.11.0/bin/node';

function workspaceRoot() {
  const folder = vscode.workspace.workspaceFolders && vscode.workspace.workspaceFolders[0];
  return folder ? folder.uri.fsPath : process.cwd();
}

function resolveWorkspacePath(settingVal, fallbackRel) {
  const raw = String(settingVal || fallbackRel);
  return path.isAbsolute(raw) ? raw : path.join(workspaceRoot(), raw);
}

function resolveNodeBin() {
  const cfg = vscode.workspace.getConfiguration('daoli');
  const configured = String(cfg.get('nodePath') || '').trim();
  if (configured) return configured;
  try {
    if (fs.existsSync(PINNED_NODE)) return PINNED_NODE;
  } catch (_) { /* ignore */ }
  return 'node';
}

// `daoli/lsp.py` severities: 1 Error, 2 Warning, 3 Information, 4 Hint.
function toSeverity(lspSeverity) {
  switch (lspSeverity) {
    case 1: return vscode.DiagnosticSeverity.Error;
    case 2: return vscode.DiagnosticSeverity.Warning;
    case 3: return vscode.DiagnosticSeverity.Information;
    case 4: return vscode.DiagnosticSeverity.Hint;
    default: return vscode.DiagnosticSeverity.Information;
  }
}

function toRange(r) {
  if (!r || !r.start || !r.end) return undefined;
  return new vscode.Range(
    new vscode.Position(Math.max(0, r.start.line | 0), Math.max(0, r.start.character | 0)),
    new vscode.Position(Math.max(0, r.end.line | 0), Math.max(0, r.end.character | 0)),
  );
}

function toMarkdown(contents) {
  const md = new vscode.MarkdownString();
  md.isTrusted = false;
  md.supportHtml = false;
  const append = (c) => {
    if (c === null || c === undefined) return;
    if (typeof c === 'string') { md.appendMarkdown(c); return; }
    if (Array.isArray(c)) { c.forEach((x, i) => { if (i) md.appendMarkdown('\n\n'); append(x); }); return; }
    if (typeof c === 'object') {
      if (c.kind === 'plaintext') { md.appendText(String(c.value ?? '')); return; }
      if (c.kind === 'markdown') { md.appendMarkdown(String(c.value ?? '')); return; }
      if ('language' in c) { md.appendCodeblock(String(c.value ?? ''), String(c.language || '')); return; }
      if ('value' in c) md.appendMarkdown(String(c.value ?? ''));
    }
  };
  append(contents);
  return md;
}

// LSP `SymbolKind` is 1-based; `vscode.SymbolKind` is 0-based (File = 0).
function toSymbolKind(kind) {
  const k = Number.isInteger(kind) ? kind - 1 : vscode.SymbolKind.Variable;
  return k >= 0 && k <= 25 ? k : vscode.SymbolKind.Variable;
}

function toDocumentSymbol(s, fallbackRange) {
  const range = toRange(s.range) || fallbackRange;
  let selection = toRange(s.selectionRange) || range;
  if (!range.contains(selection)) selection = range;
  const name = String(s.name ?? '').replace(/\s+/g, ' ').trim() || '·';
  const sym = new vscode.DocumentSymbol(name, String(s.detail ?? ''), toSymbolKind(s.kind), range, selection);
  if (Array.isArray(s.children)) sym.children = s.children.map((c) => toDocumentSymbol(c, range));
  return sym;
}

class DaoliLspClient {
  constructor(output, diagnostics) {
    this.output = output;
    this.diagnostics = diagnostics;
    this.proc = null;
    this.buffer = Buffer.alloc(0);
    this.nextId = 1;
    this.pending = new Map();
    this.ready = null;
    this.initialized = false;
    this.stopping = false;
    this.openUris = new Map(); // uri string -> vscode.Uri
  }

  log(msg) { this.output.appendLine(`[${new Date().toISOString()}] ${msg}`); }

  resolveServer() {
    const cfg = vscode.workspace.getConfiguration('daoli');
    const pythonPath = String(cfg.get('pythonPath') || 'python3');
    const cliSetting = String(cfg.get('cliPath') || 'tools/daoli.py');
    const root = workspaceRoot();
    const cliPath = path.isAbsolute(cliSetting) ? cliSetting : path.join(root, cliSetting);
    const cwd = path.isAbsolute(cliSetting) ? path.dirname(path.dirname(cliSetting)) : root;
    const school = String(cfg.get('school') || '');
    return { pythonPath, cliPath, cwd, school };
  }

  start() {
    if (this.proc) return this.ready;
    const { pythonPath, cliPath, cwd, school } = this.resolveServer();
    const args = ['-B', '-O', cliPath, 'lsp', '--stdio'];
    this.log(`starting: ${pythonPath} ${args.join(' ')} (cwd ${cwd})`);
    this.stopping = false;
    this.buffer = Buffer.alloc(0);
    let proc;
    try {
      proc = childProcess.spawn(pythonPath, args, {
        cwd,
        stdio: ['pipe', 'pipe', 'pipe'],
        env: Object.assign({}, process.env, {
          PYTHONIOENCODING: 'utf-8',
          PYTHONDONTWRITEBYTECODE: '1',
          DAOLI_SCHOOL: school,
        }),
      });
    } catch (err) {
      this.log(`spawn failed: ${err && err.message}`);
      this.ready = Promise.reject(err);
      this.ready.catch(() => {});
      return this.ready;
    }
    this.proc = proc;
    proc.stdin.on('error', (err) => this.log(`stdin: ${err.message}`));
    proc.stdout.on('data', (chunk) => this.onData(chunk));
    proc.stderr.on('data', (chunk) => this.log(`stderr: ${chunk.toString('utf8').trimEnd()}`));
    proc.on('error', (err) => {
      this.log(`server error: ${err.message}`);
      vscode.window.showWarningMessage(`见道 LSP could not start (${err.message}). Check daoli.pythonPath / daoli.cliPath.`);
      this.onExit(proc);
    });
    proc.on('exit', (code, signal) => {
      this.log(`server exited (code ${code}, signal ${signal})`);
      if (!this.stopping && code !== 0) {
        vscode.window.showWarningMessage(`见道 LSP exited (code ${code}). Run "Daoli: Restart 見道 LSP Server" to retry.`);
      }
      this.onExit(proc);
    });

    const folder = vscode.workspace.workspaceFolders && vscode.workspace.workspaceFolders[0];
    this.ready = this.request('initialize', {
      processId: process.pid,
      clientInfo: { name: 'vscode-daoli', version: '0.3.0' },
      rootUri: folder ? folder.uri.toString() : null,
      capabilities: {
        general: { positionEncodings: ['utf-16'] },
        textDocument: {
          synchronization: { dynamicRegistration: false, didSave: false },
          hover: { contentFormat: ['markdown', 'plaintext'] },
          documentSymbol: { hierarchicalDocumentSymbolSupport: true },
          publishDiagnostics: { relatedInformation: false, versionSupport: true },
        },
      },
      initializationOptions: { school },
    }).then((result) => {
      const info = result && result.serverInfo;
      this.log(`initialized ${info ? `${info.name} ${info.version}` : 'server'}`);
      this.initialized = true;
      this.notify('initialized', {});
      for (const doc of vscode.workspace.textDocuments) this.didOpen(doc);
      return result;
    });
    this.ready.catch((err) => this.log(`initialize failed: ${err && err.message}`));
    return this.ready;
  }

  onExit(proc) {
    if (this.proc !== proc) return;
    this.proc = null;
    this.initialized = false;
    this.openUris.clear();
    for (const [, p] of this.pending) {
      clearTimeout(p.timer);
      p.reject(new Error('见道 LSP server exited'));
    }
    this.pending.clear();
  }

  onData(chunk) {
    this.buffer = this.buffer.length ? Buffer.concat([this.buffer, chunk]) : chunk;
    for (;;) {
      const sep = this.buffer.indexOf(HEADER_SEPARATOR);
      if (sep < 0) return;
      const header = this.buffer.subarray(0, sep).toString('ascii');
      const m = /content-length:\s*(\d+)/i.exec(header);
      if (!m) {
        this.log(`dropping malformed header: ${JSON.stringify(header)}`);
        this.buffer = this.buffer.subarray(sep + HEADER_SEPARATOR.length);
        continue;
      }
      const len = Number(m[1]);
      const start = sep + HEADER_SEPARATOR.length;
      if (this.buffer.length < start + len) return;
      const body = this.buffer.subarray(start, start + len).toString('utf8');
      this.buffer = this.buffer.subarray(start + len);
      let msg;
      try { msg = JSON.parse(body); } catch (err) { this.log(`invalid JSON from server: ${err.message}`); continue; }
      this.dispatch(msg);
    }
  }

  dispatch(msg) {
    if (!msg || typeof msg !== 'object') return;
    if (msg.method && Object.prototype.hasOwnProperty.call(msg, 'id')) {
      this.send({ jsonrpc: '2.0', id: msg.id, error: { code: -32601, message: `Method not found: ${msg.method}` } });
      return;
    }
    if (msg.method) {
      if (msg.method === 'textDocument/publishDiagnostics') this.onDiagnostics(msg.params || {});
      else if (msg.method === 'window/logMessage' || msg.method === 'window/showMessage') this.log(String(msg.params && msg.params.message));
      return;
    }
    if (msg.id === null || msg.id === undefined) {
      if (msg.error) this.log(`server error ${msg.error.code}: ${msg.error.message}`);
      return;
    }
    const p = this.pending.get(msg.id);
    if (!p) return;
    this.pending.delete(msg.id);
    clearTimeout(p.timer);
    if (msg.error) {
      const err = new Error(`${msg.error.code}: ${msg.error.message}`);
      err.code = msg.error.code;
      p.reject(err);
    } else {
      p.resolve(msg.result === undefined ? null : msg.result);
    }
  }

  onDiagnostics(params) {
    const uriString = String(params.uri || '');
    if (!uriString) return;
    const uri = this.openUris.get(uriString) || vscode.Uri.parse(uriString);
    const items = (Array.isArray(params.diagnostics) ? params.diagnostics : []).map((d) => {
      const range = toRange(d.range) || new vscode.Range(0, 0, 0, 0);
      const diag = new vscode.Diagnostic(range, String(d.message ?? ''), toSeverity(d.severity));
      if (d.code !== undefined && d.code !== null) diag.code = String(d.code);
      diag.source = String(d.source || 'daoli');
      return diag;
    });
    this.diagnostics.set(uri, items);
  }

  send(payload) {
    if (!this.proc || !this.proc.stdin || this.proc.stdin.destroyed) return false;
    const body = Buffer.from(JSON.stringify(payload), 'utf8');
    this.proc.stdin.write(Buffer.concat([Buffer.from(`Content-Length: ${body.length}\r\n\r\n`, 'ascii'), body]));
    return true;
  }

  request(method, params, timeoutMs = REQUEST_TIMEOUT_MS) {
    const id = this.nextId++;
    return new Promise((resolve, reject) => {
      if (!this.send({ jsonrpc: '2.0', id, method, params })) {
        reject(new Error('见道 LSP server is not running'));
        return;
      }
      const timer = setTimeout(() => {
        this.pending.delete(id);
        reject(new Error(`${method} timed out after ${timeoutMs} ms`));
      }, timeoutMs);
      this.pending.set(id, { resolve, reject, timer });
    });
  }

  notify(method, params) {
    this.send({ jsonrpc: '2.0', method, params });
  }

  didOpen(doc) {
    if (!this.initialized || doc.languageId !== LANGUAGE_ID) return;
    const uri = doc.uri.toString();
    if (this.openUris.has(uri)) return;
    this.openUris.set(uri, doc.uri);
    this.notify('textDocument/didOpen', {
      textDocument: { uri, languageId: LANGUAGE_ID, version: doc.version, text: doc.getText() },
    });
  }

  didChange(event) {
    const doc = event.document;
    if (!this.initialized || doc.languageId !== LANGUAGE_ID) return;
    const uri = doc.uri.toString();
    if (!this.openUris.has(uri)) { this.didOpen(doc); return; }
    this.notify('textDocument/didChange', {
      textDocument: { uri, version: doc.version },
      contentChanges: [{ text: doc.getText() }],
    });
  }

  didClose(doc) {
    const uri = doc.uri.toString();
    if (!this.openUris.has(uri)) return;
    this.openUris.delete(uri);
    this.diagnostics.delete(doc.uri);
    if (this.initialized) this.notify('textDocument/didClose', { textDocument: { uri } });
  }

  didChangeConfiguration(school) {
    if (!this.initialized) return;
    this.notify('workspace/didChangeConfiguration', {
      settings: { daoli: { school: String(school || '') } },
    });
  }

  async verifyKernel(doc, position) {
    if (!this.initialized) {
      throw new Error('见道 LSP server is not initialized');
    }
    const uri = doc.uri.toString();
    if (!this.openUris.has(uri)) this.didOpen(doc);
    return this.request('daoli/verifyKernel', {
      textDocument: { uri },
      position: { line: position.line, character: position.character },
      export_lean: true,
    });
  }

  async hover(doc, position) {
    if (!this.initialized) return null;
    const uri = doc.uri.toString();
    if (!this.openUris.has(uri)) this.didOpen(doc);
    const result = await this.request('textDocument/hover', {
      textDocument: { uri },
      position: { line: position.line, character: position.character },
    });
    if (!result || result.contents === undefined || result.contents === null) return null;
    return new vscode.Hover(toMarkdown(result.contents), toRange(result.range));
  }

  async documentSymbols(doc) {
    if (!this.initialized) return [];
    const uri = doc.uri.toString();
    if (!this.openUris.has(uri)) this.didOpen(doc);
    const result = await this.request('textDocument/documentSymbol', { textDocument: { uri } });
    if (!Array.isArray(result)) return [];
    const whole = new vscode.Range(0, 0, Math.max(0, doc.lineCount - 1), 0);
    return result.map((s) => toDocumentSymbol(s, whole));
  }

  async stop() {
    const proc = this.proc;
    if (!proc) return;
    this.stopping = true;
    try {
      if (this.initialized) await this.request('shutdown', null, SHUTDOWN_TIMEOUT_MS);
    } catch (err) {
      this.log(`shutdown: ${err.message}`);
    }
    this.notify('exit', null);
    await new Promise((resolve) => {
      if (proc.exitCode !== null || proc.signalCode !== null) { resolve(); return; }
      const timer = setTimeout(() => { try { proc.kill('SIGTERM'); } catch (_) { /* already gone */ } resolve(); }, SHUTDOWN_TIMEOUT_MS);
      proc.once('exit', () => { clearTimeout(timer); resolve(); });
    });
    this.onExit(proc);
    this.diagnostics.clear();
  }
}

/**
 * Persistent NDJSON stdio client for `daoli-wasm/runtime/daoli_host.mjs`.
 * Keeps WASM modules compiled and cached across sidekick commands (`op 5`, `Op 15`).
 */
class DaoliHostWorker {
  constructor(output) {
    this.output = output;
    this.proc = null;
    this.buffer = '';
    this.nextId = 1;
    this.pending = new Map();
    this.stopping = false;
  }

  log(msg) { this.output.appendLine(`[wasm-host] ${msg}`); }

  ensureStarted() {
    if (this.proc) return;
    const cfg = vscode.workspace.getConfiguration('daoli');
    const hostPath = resolveWorkspacePath(cfg.get('hostScriptPath'), 'daoli-wasm/runtime/daoli_host.mjs');
    if (!fs.existsSync(hostPath)) {
      throw new Error(`daoli_host.mjs not found at ${hostPath}`);
    }
    const nodeBin = resolveNodeBin();
    this.stopping = false;
    this.buffer = '';
    this.log(`spawning ${nodeBin} ${hostPath}`);
    const proc = childProcess.spawn(nodeBin, [hostPath], {
      cwd: path.dirname(path.dirname(hostPath)),
      stdio: ['pipe', 'pipe', 'pipe'],
    });
    this.proc = proc;
    proc.stdout.on('data', (chunk) => this.onData(chunk));
    proc.stderr.on('data', (chunk) => this.log(`stderr: ${chunk.toString('utf8').trimEnd()}`));
    proc.on('error', (err) => {
      this.log(`worker error: ${err.message}`);
      this.onExit(proc, err);
    });
    proc.on('exit', (code) => {
      this.log(`worker exited (code ${code})`);
      this.onExit(proc, new Error(`daoli_host.mjs exited with code ${code}`));
    });
  }

  onExit(proc, err) {
    if (this.proc !== proc) return;
    this.proc = null;
    for (const [, p] of this.pending) {
      clearTimeout(p.timer);
      p.reject(err);
    }
    this.pending.clear();
  }

  onData(chunk) {
    this.buffer += chunk.toString('utf8');
    let nl;
    while ((nl = this.buffer.indexOf('\n')) !== -1) {
      const line = this.buffer.slice(0, nl).trim();
      this.buffer = this.buffer.slice(nl + 1);
      if (!line) continue;
      let msg;
      try { msg = JSON.parse(line); } catch (err) { this.log(`bad JSON: ${err.message}`); continue; }
      const id = msg.id;
      const p = this.pending.get(id);
      if (!p) continue;
      this.pending.delete(id);
      clearTimeout(p.timer);
      p.resolve(msg);
    }
  }

  request(req, timeoutMs = REQUEST_TIMEOUT_MS) {
    this.ensureStarted();
    const id = this.nextId++;
    const payload = Object.assign({}, req, { id });
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        this.pending.delete(id);
        reject(new Error(`daoli_host.mjs request #${id} timed out`));
      }, timeoutMs);
      this.pending.set(id, { resolve, reject, timer });
      try {
        this.proc.stdin.write(`${JSON.stringify(payload)}\n`);
      } catch (err) {
        clearTimeout(timer);
        this.pending.delete(id);
        reject(err);
      }
    });
  }

  async invokeJson(moduleName, op, bodyObj) {
    const resp = await this.request({
      action: 'invoke',
      module: moduleName,
      op,
      text: typeof bodyObj === 'string' ? bodyObj : JSON.stringify(bodyObj),
    });
    if (!resp.ok) {
      const code = resp.error && resp.error.code ? resp.error.code : 'E-WASM-HOST';
      const msg = resp.error && resp.error.message ? resp.error.message : 'WASM invocation failed';
      const err = new Error(`${code}: ${msg}`);
      err.code = code;
      throw err;
    }
    return JSON.parse(Buffer.from(resp.result_b64, 'base64').toString('utf8'));
  }

  async invokeBytes(moduleName, op, buf) {
    const resp = await this.request({
      action: 'invoke',
      module: moduleName,
      op,
      data: Buffer.from(buf).toString('base64'),
    });
    if (!resp.ok) {
      const code = resp.error && resp.error.code ? resp.error.code : 'E-WASM-HOST';
      const msg = resp.error && resp.error.message ? resp.error.message : 'WASM invocation failed';
      const err = new Error(`${code}: ${msg}`);
      err.code = code;
      throw err;
    }
    return JSON.parse(Buffer.from(resp.result_b64, 'base64').toString('utf8'));
  }

  async stop() {
    const proc = this.proc;
    if (!proc) return;
    this.stopping = true;
    try { proc.stdin.end(); } catch (_) { /* ignore */ }
    await new Promise((resolve) => {
      if (proc.exitCode !== null || proc.signalCode !== null) { resolve(); return; }
      const timer = setTimeout(() => { try { proc.kill('SIGTERM'); } catch (_) { /* ignore */ } resolve(); }, SHUTDOWN_TIMEOUT_MS);
      proc.once('exit', () => { clearTimeout(timer); resolve(); });
    });
    this.onExit(proc, new Error('daoli_host.mjs stopped'));
  }
}

let client = null;
let hostWorker = null;
let hoverDocsCache = { path: null, mtimeMs: -1, entries: [] };

function lspEnabled() {
  return Boolean(vscode.workspace.getConfiguration('daoli').get('enableLsp', true));
}

async function restart() {
  if (client) await client.stop();
  if (client && lspEnabled()) {
    client.start();
    try { await client.ready; } catch (_) { /* logged by the client */ }
  }
}

function loadHoverDocs() {
  const cfg = vscode.workspace.getConfiguration('daoli');
  const docsPath = resolveWorkspacePath(cfg.get('hoverDocsPath'), 'spec/dist/hover_docs.json');
  if (!fs.existsSync(docsPath)) {
    throw new Error(`hover_docs.json not found at ${docsPath}`);
  }
  const st = fs.statSync(docsPath);
  if (hoverDocsCache.path === docsPath && hoverDocsCache.mtimeMs === Math.trunc(st.mtimeMs)) {
    return hoverDocsCache.entries;
  }
  const parsed = JSON.parse(fs.readFileSync(docsPath, 'utf8'));
  const entries = Array.isArray(parsed.entries) ? parsed.entries : [];
  hoverDocsCache = { path: docsPath, mtimeMs: Math.trunc(st.mtimeMs), entries };
  return entries;
}

function extractYuTextFromEditor(editor) {
  if (!editor) return '';
  const sel = editor.selection;
  let text = sel && !sel.isEmpty
    ? editor.document.getText(sel)
    : editor.document.lineAt(sel.active.line).text;
  text = text.trim();
  // Strip Lean/C line comments so `.lean` comments with 中文 语 parse cleanly
  text = text.replace(/^(?:--+|\/\/+|\/-|\*+)\s*/, '').replace(/\s*\*\/$/, '').replace(/\s*-\/$/, '').trim();
  return text;
}

function defaultGoalPathForCert(certPath) {
  if (certPath.endsWith('.dcert') && !certPath.endsWith('.goal.dcert')) {
    const twin = `${certPath.slice(0, -6)}.goal.dcert`;
    if (fs.existsSync(twin)) return twin;
  }
  const appended = `${certPath}.goal.dcert`;
  if (fs.existsSync(appended)) return appended;
  return null;
}

function buildDcertVerifyFrame(certBuf, goalBuf, ceilings) {
  const c = ceilings || {};
  const maxSteps = Number(c.max_steps || 200000000) >>> 0;
  const maxBranches = Number(c.max_level_branches || 16777216) >>> 0;
  const maxTrav = Number(c.max_traversals || 2000000000) >>> 0;
  const maxDepth = Number(c.max_depth || 2048) >>> 0;
  const maxAlloc = Number(c.max_alloc_bytes || 1073741824) >>> 0;
  const frame = Buffer.allocUnsafe(20 + 4 + certBuf.length + 4 + goalBuf.length);
  let off = 0;
  frame.writeUInt32LE(maxSteps, off); off += 4;
  frame.writeUInt32LE(maxBranches, off); off += 4;
  frame.writeUInt32LE(maxTrav, off); off += 4;
  frame.writeUInt32LE(maxDepth, off); off += 4;
  frame.writeUInt32LE(maxAlloc, off); off += 4;
  frame.writeUInt32LE(certBuf.length, off); off += 4;
  certBuf.copy(frame, off); off += certBuf.length;
  frame.writeUInt32LE(goalBuf.length, off); off += 4;
  goalBuf.copy(frame, off);
  return frame;
}

async function handleParseYuAtCursor(output) {
  const editor = vscode.window.activeTextEditor;
  let yuText = extractYuTextFromEditor(editor);
  if (!yuText) {
    yuText = await vscode.window.showInputBox({
      prompt: 'Enter 中文 语 sentence to parse via daoli-cgg Op 15',
      placeHolder: '外推则坠。',
    });
  }
  if (!yuText) return;

  output.appendLine('--- 见道 Parse 中文 语 (Op 15) ---');
  output.appendLine(`input: ${yuText}`);

  let op15Res = null;
  let op15Err = null;
  try {
    op15Res = await hostWorker.invokeJson('cgg', 15, {
      surface: 'zh',
      source: yuText,
    });
    output.appendLine(`status: ${op15Res.status || 'UNKNOWN'} (parse_count=${op15Res.parse_count ?? 'n/a'}, stratum=${op15Res.stratum || 'S1'})`);
    if (Array.isArray(op15Res.unmapped_glyphs) && op15Res.unmapped_glyphs.length) {
      output.appendLine(`unmapped_glyphs (依然未知): ${op15Res.unmapped_glyphs.join(', ')}`);
    }
    output.appendLine(JSON.stringify(op15Res, null, 2));
  } catch (err) {
    op15Err = err;
    output.appendLine(`Op 15 unavailable or rejected gracefully: ${err && err.message}`);
  }
  output.show(true);

  const msg = op15Res && op15Res.ok !== false
    ? `见道 Op 15: ${op15Res.status || 'OK'} (parses=${op15Res.parse_count ?? 1})`
    : `见道 Op 15 unavailable (${op15Err ? op15Err.message : (op15Res && op15Res.error ? op15Res.error.code : 'unknown')})`;

  const choice = await vscode.window.showInformationMessage(
    msg,
    'Insert 读 (U) skeleton',
    'Insert 文/律 (S1) skeleton',
    'Dismiss',
  );
  if (!editor || !choice || choice === 'Dismiss') return;
  const escaped = yuText.replace(/\\/g, '\\\\').replace(/"/g, '\\"');
  const snippet = choice.startsWith('Insert 读')
    ? `\n读 r_reading { src_span := "cursor", Δ_premise := ["依然未知"], 正读 := "${escaped}", 竞读 := "alternative reading" }\n`
    : `\n-- [文/语] ${yuText}\n律 claim_of_yu : Prop := True\n`;
  await editor.edit((eb) => {
    eb.insert(editor.selection.active, snippet);
  });
}

async function handleVerifyDcertFile(output) {
  const editor = vscode.window.activeTextEditor;
  let certPath = null;
  if (editor && editor.document && editor.document.uri.scheme === 'file' && editor.document.uri.fsPath.endsWith('.dcert') && !editor.document.uri.fsPath.endsWith('.goal.dcert')) {
    certPath = editor.document.uri.fsPath;
  } else {
    const picked = await vscode.window.showOpenDialog({
      canSelectMany: false,
      openLabel: 'Select .dcert bundle',
      filters: { 'Daoli DCERT': ['dcert'] },
    });
    if (!picked || !picked.length) return;
    certPath = picked[0].fsPath;
  }

  let goalPath = defaultGoalPathForCert(certPath);
  if (!goalPath) {
    const pickedGoal = await vscode.window.showOpenDialog({
      canSelectMany: false,
      openLabel: 'Select .goal.dcert expectation bundle',
      filters: { 'Daoli Goal DCERT': ['dcert'] },
    });
    if (!pickedGoal || !pickedGoal.length) return;
    goalPath = pickedGoal[0].fsPath;
  }

  try {
    const certBuf = fs.readFileSync(certPath);
    const goalBuf = fs.readFileSync(goalPath);
    const info = await hostWorker.invokeBytes('kernel', 4, Buffer.alloc(0));
    const frame = buildDcertVerifyFrame(certBuf, goalBuf, info && info.ceilings);
    const res = await hostWorker.invokeBytes('kernel', 5, frame);
    output.appendLine('--- 见道 DCERT\\x01 Verification (daoli-kernel v1.1 op 5) ---');
    output.appendLine(`cert: ${certPath}`);
    output.appendLine(`goal: ${goalPath}`);
    output.appendLine(JSON.stringify(res, null, 2));
    output.show(true);
    if (res && res.ok) {
      const shaShort = String(res.sha256 || '').slice(0, 12);
      vscode.window.showInformationMessage(
        `见道 DCERT Verified: root=${res.root_id} stratum=${res.stratum} sha256=${shaShort}… steps=${res.steps} [NEVER_CERTIFIED_BY_FINITE_LOGS]`,
      );
    } else {
      vscode.window.showWarningMessage(
        `见道 DCERT Rejected (${res ? res.code : 'UNKNOWN'}): ${res ? res.detail : ''}`,
      );
    }
  } catch (err) {
    output.appendLine(`verifyDcertFile error: ${err && err.message}`);
    output.show(true);
    vscode.window.showWarningMessage(`见道 DCERT verification failed: ${err && err.message}`);
  }
}

async function handleLookupRosetta(output) {
  let entries;
  try {
    entries = loadHoverDocs();
  } catch (err) {
    vscode.window.showWarningMessage(`见道 Rosetta lookup unavailable: ${err && err.message}`);
    return;
  }
  const editor = vscode.window.activeTextEditor;
  let initialQuery = '';
  if (editor) {
    const sel = editor.selection;
    if (sel && !sel.isEmpty) {
      initialQuery = editor.document.getText(sel).trim();
    } else {
      const wordRange = editor.document.getWordRangeAtPosition(sel.active);
      if (wordRange) initialQuery = editor.document.getText(wordRange).trim();
    }
  }

  const pickItems = entries.map((e) => {
    const surf = e.surfaces || {};
    const label = `${surf.wen || e.key} · ${surf.zh || ''} · ${surf.ascii || ''}`.replace(/\s+·\s+$/g, '');
    return {
      label,
      description: `[${e.stratum || 'S1'}] ${e.fiber || e.kind || ''} (${e.concept_id || e.key})`,
      detail: String(e.doc || ''),
      entry: e,
    };
  });

  // Sort exact/substring matches with initialQuery to the top without hiding other entries
  if (initialQuery) {
    const q = initialQuery.toLowerCase();
    pickItems.sort((a, b) => {
      const am = (a.label + a.description + a.detail).toLowerCase().includes(q) ? 0 : 1;
      const bm = (b.label + b.description + b.detail).toLowerCase().includes(q) ? 0 : 1;
      return am - bm;
    });
  }

  const chosen = await vscode.window.showQuickPick(pickItems, {
    placeHolder: initialQuery ? `Search 道理 Rosetta (hint: ${initialQuery})` : 'Search 道理 Rosetta (`spec/dist/hover_docs.json`)',
    matchOnDescription: true,
    matchOnDetail: true,
  });
  if (!chosen) return;

  const e = chosen.entry;
  const surf = e.surfaces || {};
  output.appendLine('--- 见道 道理 Rosetta Lookup ---');
  output.appendLine(`key: ${e.key} (concept_id: ${e.concept_id})`);
  output.appendLine(`stratum: ${e.stratum} | fiber: ${e.fiber} | forbid_lean_anchors: ${Boolean(e.forbid_lean_anchors)}`);
  output.appendLine(`surfaces: 文=${surf.wen || ''} | 中文=${surf.zh || ''} | ASCII=${surf.ascii || ''}`);
  output.appendLine(`doc: ${e.doc || ''}`);
  output.show(true);

  if (editor && surf.wen) {
    const action = await vscode.window.showInformationMessage(
      `${surf.wen} (${surf.zh} / ${surf.ascii}) [${e.stratum}]: ${e.doc}`,
      'Insert 文 surface',
      'Insert ASCII surface',
      'Close',
    );
    if (action === 'Insert 文 surface') {
      await editor.edit((eb) => eb.insert(editor.selection.active, String(surf.wen)));
    } else if (action === 'Insert ASCII surface') {
      await editor.edit((eb) => eb.insert(editor.selection.active, String(surf.ascii || surf.wen)));
    }
  }
}

function hasJsonFloatLiteral(rawText) {
  if (typeof rawText !== 'string') return false;
  const withoutStrings = rawText.replace(/"(?:\\.|[^"\\])*"/g, '""');
  return /-?\d+(?:\.\d+[eE][+-]?\d+|\.\d+|[eE][+-]?\d+)/.test(withoutStrings);
}

function escapeHtml(val) {
  return String(val ?? '')
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;')
    .replace(/'/g, '&#39;');
}

function formatTraceLineageText(trace) {
  const t = trace && typeof trace === 'object' ? trace : {};
  const obj = t.observable_object && typeof t.observable_object === 'object' ? t.observable_object : {};
  const summary = t.summary && typeof t.summary === 'object' ? t.summary : {};
  const steps = Array.isArray(t.steps) ? t.steps : [];
  const cert = t.overall_certification || 'NEVER_CERTIFIED_BY_FINITE_LOGS';
  const lines = [
    '--- 见道 StepLedger (行迹) Trace Lineage ---',
    THREE_REGISTER_HEADER,
    `overall_certification: ${cert}`,
    `schema: ${t.schema || 'daoli-trace-v1'} | verdict: ${t.verdict || 'UNDECIDED'} | stratum: ${t.stratum || 'S2'} | source_mode: ${t.source_mode || 'object_tracer'}`,
    `界体 ObservableObject: ${obj.object_id || t.trace_id || 'unnamed'} (${obj.domain || 'general'}) | ${obj.open_boundary_marker || '界外: 依然未知'} | unmapped_slots=${JSON.stringify(obj.unmapped_slots || [])}`,
    `summary: steps=${summary.total_steps ?? steps.length}, max_stratum=${summary.max_stratum || t.stratum || 'S2'}, has_open_locus=${Boolean(summary.has_open_locus)}, blindness=${Boolean(summary.any_blindness_witnessed)}, backaction=${Boolean(summary.any_backaction)}, capture=${Boolean(summary.any_capture)}, ker_collision=${Boolean(summary.any_ker_model_collision)}, widening_events=${summary.widening_events ?? 0}, final_reserve=${summary.final_reserve_rat || '0/1'}, final_headroom=${summary.final_headroom_rat || '0/1'}`,
  ];
  for (let i = 0; i < steps.length; i += 1) {
    const s = steps[i] || {};
    const f = s.fiber || {};
    const c = s.coupling || {};
    const o = s.oplax_seam || {};
    const sf = s.support_flow || {};
    const of = s.open_future || {};
    const ta = s.taint || {};
    const bm = s.boundary_and_monitor || {};
    lines.push(`Step #${s.step_index ?? i} (${s.from_state || '?'} -> ${s.to_state || '?'}, verb=${s.verb || '行'}, cert=${s.overall_certification || cert}):`);
    lines.push(`  [Dim 1 Fiber/LossLedger] action=${f.fiber_action || '?'}, fate=${f.fate || '?'}, quotient_blindness_witnessed=${Boolean(f.quotient_blindness_witnessed)}, mass_outside=${f.mass_outside_floor_rat || '0/1'}, ledger=${(f.loss_ledger || []).length}`);
    lines.push(`  [Dim 2 Coupling] observed=${c.observed_locus || '?'}, mutated=${JSON.stringify(c.mutated_loci || [])}, uncoupled_ok=${Boolean(c.uncoupled_invariance_ok)}, cond_non_disturb_ok=${Boolean(c.conditional_non_disturbance_ok)}, backaction=${Boolean(c.backaction_witness)}`);
    lines.push(`  [Dim 3 χ_t/SupportFlow/AG EF] chi=${o.chi_tag || 'NOT_APPLICABLE'} (BC=${Boolean(o.beck_chevalley_holds)}), reserve=${sf.reserve_before || '0/1'}->${sf.reserve_after || '0/1'} (floor=${sf.floor || '0/1'}, headroom=${sf.headroom || '0/1'}, depleted=${Boolean(sf.depleted)}), branch=${of.branch || 'undecided'}, ag_ef=${Boolean(of.ag_ef_viable)}, 自盲吸锁=${Boolean(of.self_sealing_detected)}, 映[撤]=${Boolean(of.revocable_handoff)}`);
    const vtList = Object.entries(ta.var_taints || {}).map(([k, v]) => {
      const vs = (v && v.stratum) || 'S2';
      const va = (vs === 'S3' || vs === 'U') ? [] : ((v && v.lean_anchors) || []);
      return `${k}[${vs}${v && v.unmapped_yet ? ' 依然未知' : ''}]:anchors=${JSON.stringify(va)}`;
    });
    const stepAnchors = (ta.step_stratum === 'S3' || ta.step_stratum === 'U') ? [] : (ta.lean_anchors || []);
    lines.push(`  [Dim 4 Taint] step_stratum=${ta.step_stratum || t.stratum || 'S2'}, has_unmapped_yet=${Boolean(ta.has_unmapped_yet)}, lean_anchors=${JSON.stringify(stepAnchors)}, vars={${vtList.join(', ')}}`);
    lines.push(`  [Dim 5 界外/Ker(π_model)->拓界] ${bm.boundary_marker || '界外: 依然未知'} (${bm.epistemic_status || 'mapped'}), wall=${bm.wall_tag || 'NONE'}, ville_crossed=${Boolean(bm.ville_crossed)}, ker_pi_model_collision=${Boolean(bm.ker_pi_model_collision)}, widening=${bm.widening_action || 'NONE'}, added=${JSON.stringify(bm.added_observables || [])}`);
  }
  return lines.join('\n');
}

function buildTraceLineageHtml(trace, cspSource = '') {
  const nonce = crypto.randomBytes(16).toString('hex');
  const t = trace && typeof trace === 'object' ? trace : {};
  const obj = t.observable_object && typeof t.observable_object === 'object' ? t.observable_object : {};
  const summary = t.summary && typeof t.summary === 'object' ? t.summary : {};
  const steps = Array.isArray(t.steps) ? t.steps : [];
  const cert = t.overall_certification || 'NEVER_CERTIFIED_BY_FINITE_LOGS';
  const openMarker = obj.open_boundary_marker || '界外: 依然未知';
  const unmappedSlots = Array.isArray(obj.unmapped_slots) ? obj.unmapped_slots : [];
  const topStratum = String(t.stratum || obj.stratum || 'S2');
  const topAnchors = (topStratum === 'S3' || topStratum === 'U') ? [] : (Array.isArray(t.lean_anchors) ? t.lean_anchors : []);

  const stepCards = steps.map((s, idx) => {
    const f = s.fiber || {};
    const c = s.coupling || {};
    const o = s.oplax_seam || {};
    const sf = s.support_flow || {};
    const of = s.open_future || {};
    const ta = s.taint || {};
    const bm = s.boundary_and_monitor || {};
    const sStratum = String(ta.step_stratum || topStratum);
    const sAnchors = (sStratum === 'S3' || sStratum === 'U') ? [] : (Array.isArray(ta.lean_anchors) ? ta.lean_anchors : []);
    const varRows = Object.entries(ta.var_taints || {}).map(([k, v]) => {
      const vs = String((v && v.stratum) || 'S2');
      const va = (vs === 'S3' || vs === 'U') ? [] : (Array.isArray(v && v.lean_anchors) ? v.lean_anchors : []);
      return `<li><code>${escapeHtml(k)} [${escapeHtml(vs)}${v && v.unmapped_yet ? ' 依然未知' : ''}]</code> · lean_anchors: [${escapeHtml(va.join(', '))}]</li>`;
    }).join('');
    const lossRows = (Array.isArray(f.loss_ledger) ? f.loss_ledger : []).map((it) => {
      const bw = it.blindness_witness ? ` · 界盲(${escapeHtml(it.blindness_witness.state_a)}, ${escapeHtml(it.blindness_witness.state_b)})` : '';
      return `<li><code>${escapeHtml(it.item_id)}: ${escapeHtml(it.status)}</code>${bw}</li>`;
    }).join('');

    return `<section class="card">
      <div class="hdr">
        <strong>Step #${escapeHtml(s.step_index ?? idx)}: ${escapeHtml(s.from_state || '?')} → ${escapeHtml(s.to_state || '?')} (verb: ${escapeHtml(s.verb || '行')})</strong>
        <span class="badge">${escapeHtml(s.overall_certification || cert)}</span>
      </div>
      <div class="grid">
        <div class="dim">
          <h3>Dim 1 · Fiber / LossLedger / 界盲</h3>
          <p>action=${escapeHtml(f.fiber_action || '?')} · fate=${escapeHtml(f.fate || '?')} · 界盲=${escapeHtml(Boolean(f.quotient_blindness_witnessed))} · mass_outside=${escapeHtml(f.mass_outside_floor_rat || '0/1')}</p>
          ${lossRows ? `<ul>${lossRows}</ul>` : ''}
        </div>
        <div class="dim">
          <h3>Dim 2 · Coupling / Backaction</h3>
          <p>observed=${escapeHtml(c.observed_locus || '?')} · mutated=[${escapeHtml((c.mutated_loci || []).join(', '))}]</p>
          <p>uncoupled_ok=${escapeHtml(Boolean(c.uncoupled_invariance_ok))} · cond_non_disturb_ok=${escapeHtml(Boolean(c.conditional_non_disturbance_ok))} · backaction=${escapeHtml(Boolean(c.backaction_witness))}</p>
        </div>
        <div class="dim">
          <h3>Dim 3 · χ_t / SupportFlow / AG EF · 自盲吸锁</h3>
          <p>χ_t=${escapeHtml(o.chi_tag || 'NOT_APPLICABLE')} (BC=${escapeHtml(Boolean(o.beck_chevalley_holds))}, χ⁻¹=${escapeHtml(Boolean(o.chi_inv_admissible))})</p>
          <p>reserve: ${escapeHtml(sf.reserve_before || '0/1')} → ${escapeHtml(sf.reserve_after || '0/1')} · floor=${escapeHtml(sf.floor || '0/1')} · headroom=${escapeHtml(sf.headroom || '0/1')} · depleted=${escapeHtml(Boolean(sf.depleted))}</p>
          <p>branch=${escapeHtml(of.branch || 'undecided')} · AG EF=${escapeHtml(Boolean(of.ag_ef_viable))} · 自盲吸锁=${escapeHtml(Boolean(of.self_sealing_detected))} · 映[撤]=${escapeHtml(Boolean(of.revocable_handoff))}</p>
        </div>
        <div class="dim">
          <h3>Dim 4 · Taint (S1/S2/S3/U + 依然未知)</h3>
          <p>step_stratum=${escapeHtml(sStratum)} · unmapped_yet=${escapeHtml(Boolean(ta.has_unmapped_yet))} · lean_anchors=[${escapeHtml(sAnchors.join(', '))}]</p>
          ${varRows ? `<ul>${varRows}</ul>` : ''}
        </div>
        <div class="dim">
          <h3>Dim 5 · 界外 / Ker(π_model) → 拓界</h3>
          <p>${escapeHtml(bm.boundary_marker || openMarker)} · status=${escapeHtml(bm.epistemic_status || 'mapped')}</p>
          <p>wall=${escapeHtml(bm.wall_tag || 'NONE')} · ville_crossed=${escapeHtml(Boolean(bm.ville_crossed))} · Ker(π_model)=${escapeHtml(Boolean(bm.ker_pi_model_collision))}</p>
          <p>widening=${escapeHtml(bm.widening_action || 'NONE')} · +[${escapeHtml((bm.added_observables || []).join(', '))}]</p>
        </div>
      </div>
    </section>`;
  }).join('');

  const styleSrc = cspSource ? `${cspSource} 'nonce-${nonce}'` : `'nonce-${nonce}'`;
  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src ${styleSrc};">
<title>见道 StepLedger (行迹) Trace Lineage</title>
<style nonce="${nonce}">
body{font-family:ui-monospace,Menlo,monospace;background:#101a19;color:#dce8e3;margin:0;padding:16px}
.banner,.card{border:1px solid #34443e;background:#15221e;border-radius:4px;padding:12px;margin-bottom:12px}
.hdr{display:flex;justify-content:space-between;flex-wrap:wrap;gap:8px;margin-bottom:8px}
.badge{border:1px solid #53886d;color:#a7d9bf;padding:2px 6px;border-radius:3px;font-size:12px}
.open-badge{border-color:#8a7e4a;color:#e9d8a6}
.grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(240px,1fr));gap:8px}
.dim{border:1px solid #283a33;background:#101b17;border-radius:3px;padding:8px}
h3{margin:0 0 6px;font-size:12px;color:#a7d9bf;text-transform:uppercase}
p,li{margin:3px 0;font-size:12px;line-height:1.45}
ul{padding-left:16px;margin:4px 0}
</style>
</head>
<body>
  <section class="banner">
    <div>${escapeHtml(THREE_REGISTER_HEADER)}</div>
    <div class="hdr">
      <strong>验 ⊭ ${escapeHtml(cert)}</strong>
      <span class="badge">${escapeHtml(t.verdict || 'UNDECIDED')} · Stratum ${escapeHtml(topStratum)} · lean_anchors=[${escapeHtml(topAnchors.join(', '))}]</span>
      <span class="badge open-badge">${escapeHtml(openMarker)}${unmappedSlots.length ? ` (${escapeHtml(unmappedSlots.join(', '))})` : ''}</span>
    </div>
    <p>界体 ObservableObject: ${escapeHtml(obj.object_id || t.trace_id || 'unnamed')} (${escapeHtml(obj.domain || 'general')}) · steps=${escapeHtml(summary.total_steps ?? steps.length)} · final_reserve=${escapeHtml(summary.final_reserve_rat || '0/1')} · headroom=${escapeHtml(summary.final_headroom_rat || '0/1')}</p>
  </section>
  ${stepCards}
</body>
</html>`;
}

async function handleInspectTraceLineage(output) {
  const editor = vscode.window.activeTextEditor;
  let filePath = null;
  if (editor && editor.document && editor.document.uri && editor.document.uri.scheme === 'file' && editor.document.uri.fsPath.endsWith('.json')) {
    filePath = editor.document.uri.fsPath;
  } else {
    const picked = await vscode.window.showOpenDialog({
      canSelectMany: false,
      openLabel: 'Select daoli-trace-v1 or spec JSON',
      filters: { 'Daoli Trace / JSON': ['json'] },
    });
    if (!picked || !picked.length) return null;
    filePath = picked[0].fsPath;
  }

  let rawText;
  try {
    rawText = fs.readFileSync(filePath, 'utf8');
  } catch (err) {
    vscode.window.showWarningMessage(`见道 Trace failed to read ${filePath}: ${err && err.message}`);
    return null;
  }
  if (hasJsonFloatLiteral(rawText)) {
    const msg = `COMPILE_ERROR:FLOAT_FORBIDDEN in ${path.basename(filePath)} (use integers or exact "p/q" strings)`;
    output.appendLine(`--- 见道 StepLedger (行迹) Rejected ---\n${msg}`);
    output.show(true);
    vscode.window.showWarningMessage(`见道 Trace Rejected: ${msg}`);
    return null;
  }

  let parsed;
  try {
    parsed = JSON.parse(rawText);
  } catch (err) {
    vscode.window.showWarningMessage(`见道 Trace invalid JSON: ${err && err.message}`);
    return null;
  }

  let trace = null;
  if (parsed && typeof parsed === 'object' && (parsed.schema === 'daoli-trace-v1' || parsed.schema_version === 'daoli-trace-v1')) {
    trace = parsed;
  } else {
    const cfg = vscode.workspace.getConfiguration('daoli');
    const pythonPath = String(cfg.get('pythonPath') || 'python3');
    const cliSetting = String(cfg.get('cliPath') || 'tools/daoli.py');
    const root = workspaceRoot();
    const cliPath = path.isAbsolute(cliSetting) ? cliSetting : path.join(root, cliSetting);
    const cwd = path.isAbsolute(cliSetting) ? path.dirname(path.dirname(cliSetting)) : root;
    let outText = '';
    for (const subcmd of ['trace', 'guard']) {
      try {
        outText = childProcess.execFileSync(pythonPath, ['-B', '-O', cliPath, subcmd, filePath, '--json'], {
          cwd,
          encoding: 'utf8',
          env: Object.assign({}, process.env, { PYTHONIOENCODING: 'utf-8', PYTHONDONTWRITEBYTECODE: '1' }),
        });
        break;
      } catch (err) {
        if (err && (err.status === 3 || err.status === 0) && err.stdout) {
          outText = String(err.stdout);
          break;
        }
        if (subcmd === 'guard') {
          output.appendLine(`inspectTraceLineage CLI failed: ${err && err.message}`);
          output.show(true);
          vscode.window.showWarningMessage(`见道 Trace CLI failed: ${err && err.message}`);
          return null;
        }
      }
    }
    if (hasJsonFloatLiteral(outText)) {
      vscode.window.showWarningMessage('见道 Trace CLI emitted forbidden float literal');
      return null;
    }
    trace = JSON.parse(outText);
  }

  const summaryText = formatTraceLineageText(trace);
  output.appendLine(summaryText);
  output.show(true);

  if (typeof vscode.window.createWebviewPanel === 'function') {
    const panel = vscode.window.createWebviewPanel(
      'daoliTraceLineage',
      `行迹 StepLedger: ${path.basename(filePath)}`,
      vscode.ViewColumn ? vscode.ViewColumn.Beside : 2,
      { enableScripts: false },
    );
    panel.webview.html = buildTraceLineageHtml(trace, panel.webview.cspSource || '');
  }

  const cert = trace.overall_certification || 'NEVER_CERTIFIED_BY_FINITE_LOGS';
  const stepCount = Array.isArray(trace.steps) ? trace.steps.length : 0;
  vscode.window.showInformationMessage(
    `见道 StepLedger: ${trace.verdict || 'UNDECIDED'} (${stepCount} steps, stratum=${trace.stratum || 'S2'}) [${cert}]`,
  );
  return trace;
}

function activate(context) {
  const output = vscode.window.createOutputChannel('见道 · Daoli LSP');
  const diagnostics = vscode.languages.createDiagnosticCollection('daoli');
  client = new DaoliLspClient(output, diagnostics);
  hostWorker = new DaoliHostWorker(output);
  const selector = { language: LANGUAGE_ID };

  context.subscriptions.push(
    output,
    diagnostics,
    vscode.workspace.onDidOpenTextDocument((doc) => client.didOpen(doc)),
    vscode.workspace.onDidChangeTextDocument((e) => client.didChange(e)),
    vscode.workspace.onDidCloseTextDocument((doc) => client.didClose(doc)),
    vscode.languages.registerHoverProvider(selector, {
      provideHover(doc, position) {
        return client.hover(doc, position).catch((err) => { client.log(`hover: ${err.message}`); return null; });
      },
    }),
    vscode.languages.registerDocumentSymbolProvider(selector, {
      provideDocumentSymbols(doc) {
        return client.documentSymbols(doc).catch((err) => { client.log(`documentSymbol: ${err.message}`); return []; });
      },
    }),
    vscode.commands.registerCommand('daoli.restartLsp', async () => {
      await restart();
      vscode.window.setStatusBarMessage(lspEnabled() ? '见道 LSP restarted' : '见道 LSP disabled (daoli.enableLsp)', 3000);
    }),
    vscode.commands.registerCommand('daoli.verifyKernel', async () => {
      const editor = vscode.window.activeTextEditor;
      if (!editor || editor.document.languageId !== LANGUAGE_ID) {
        vscode.window.showInformationMessage('Open a Daoli (.wen / .daoli / .dl) document to verify at cursor.');
        return;
      }
      if (!lspEnabled()) {
        vscode.window.showWarningMessage('见道 LSP is disabled (daoli.enableLsp = false).');
        return;
      }
      try {
        if (!client.proc) client.start();
        if (client.ready) await client.ready;
        const verdict = await client.verifyKernel(editor.document, editor.selection.active);
        const shaShort = verdict && verdict.sha256 ? String(verdict.sha256).slice(0, 12) : 'none';
        const dcertLen = verdict && verdict.dcert_len !== null && verdict.dcert_len !== undefined ? verdict.dcert_len : 'n/a';
        output.appendLine('--- 见道 Kernel Verification ---');
        output.appendLine(`sentence: ${verdict && verdict.sentence ? verdict.sentence : ''}`);
        output.appendLine(`school: ${verdict && verdict.school ? verdict.school : 'neutral'}`);
        output.appendLine(`op: ${verdict && verdict.op !== null && verdict.op !== undefined ? verdict.op : 'none'}`);
        output.appendLine(`status: ${verdict && verdict.status ? verdict.status : 'UNKNOWN'} (kernel_verified=${Boolean(verdict && verdict.kernel_verified)})`);
        output.appendLine(`overall_certification: ${verdict && verdict.overall_certification ? verdict.overall_certification : 'NEVER_CERTIFIED_BY_FINITE_LOGS'}`);
        output.appendLine(`sha256: ${verdict && verdict.sha256 ? verdict.sha256 : 'none'}`);
        output.appendLine(`dcert_len: ${dcertLen}`);
        if (verdict && verdict.lean4) {
          output.appendLine('lean4:');
          output.appendLine(String(verdict.lean4));
        }
        output.show(true);
        if (verdict && verdict.kernel_verified) {
          vscode.window.showInformationMessage(
            `见道 Verified (Op ${verdict.op}): sha256=${shaShort}… dcert=${dcertLen}B [${verdict.overall_certification}]`,
          );
        } else if (verdict && verdict.status === 'UNDECIDED_UNMAPPED_YET') {
          vscode.window.showInformationMessage(
            `见道 Rule 2 依然未知: ${verdict.status} [${verdict.overall_certification}]`,
          );
        } else {
          vscode.window.showWarningMessage(
            `见道 Kernel Verdict: ${verdict ? verdict.status : 'UNKNOWN'} [${verdict && verdict.overall_certification ? verdict.overall_certification : 'NEVER_CERTIFIED_BY_FINITE_LOGS'}]`,
          );
        }
      } catch (err) {
        client.log(`verifyKernel: ${err && err.message}`);
        vscode.window.showWarningMessage(`见道 verifyKernel failed: ${err && err.message}`);
      }
    }),
    vscode.commands.registerCommand('daoli.parseYuAtCursor', () => handleParseYuAtCursor(output)),
    vscode.commands.registerCommand('daoli.verifyDcertFile', () => handleVerifyDcertFile(output)),
    vscode.commands.registerCommand('daoli.lookupRosetta', () => handleLookupRosetta(output)),
    vscode.commands.registerCommand('daoli.inspectTraceLineage', () => handleInspectTraceLineage(output)),
    vscode.workspace.onDidChangeConfiguration((e) => {
      if (!e.affectsConfiguration('daoli')) return;
      const needsRestart =
        e.affectsConfiguration('daoli.enableLsp') ||
        e.affectsConfiguration('daoli.pythonPath') ||
        e.affectsConfiguration('daoli.cliPath') ||
        e.affectsConfiguration('daoli.serverCommand');
      if (needsRestart) {
        restart();
        return;
      }
      if (e.affectsConfiguration('daoli.school') && client && client.initialized) {
        const school = String(vscode.workspace.getConfiguration('daoli').get('school') || '');
        client.log(`school changed dynamically -> ${JSON.stringify(school)}`);
        client.didChangeConfiguration(school);
      }
    }),
  );

  // Only auto-start LSP when LSP is enabled and at least one `.wen`/`.daoli`/`.dl` document is open
  // or activated on language `daoli`, keeping `.lean` sessions light and non-conflicting.
  const hasDaoliDoc = vscode.workspace.textDocuments.some((d) => d.languageId === LANGUAGE_ID);
  if (lspEnabled() && hasDaoliDoc) client.start();
}

async function deactivate() {
  const c = client;
  const w = hostWorker;
  client = null;
  hostWorker = null;
  await Promise.all([
    c ? c.stop() : Promise.resolve(),
    w ? w.stop() : Promise.resolve(),
  ]);
}

module.exports = {
  activate,
  deactivate,
  buildDcertVerifyFrame,
  defaultGoalPathForCert,
  hasJsonFloatLiteral,
  formatTraceLineageText,
  buildTraceLineageHtml,
};
