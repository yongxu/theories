'use strict';
// Seeing the Way · 见道 — local VS Code client for `daoli lsp --stdio` (`daoli/lsp.py`).
// Zero npm dependencies: only the built-in `vscode`, `child_process` and `path` modules.
// JSON-RPC 2.0 with LSP `Content-Length` framing; full text sync; UTF-16 positions (the
// server's `positionEncoding`, which is also VS Code's native column unit).

const vscode = require('vscode');
const childProcess = require('child_process');
const path = require('path');

const LANGUAGE_ID = 'daoli';
const REQUEST_TIMEOUT_MS = 30000;
const SHUTDOWN_TIMEOUT_MS = 2000;
const HEADER_SEPARATOR = Buffer.from('\r\n\r\n', 'ascii');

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
    const folder = vscode.workspace.workspaceFolders && vscode.workspace.workspaceFolders[0];
    const root = folder ? folder.uri.fsPath : process.cwd();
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
      clientInfo: { name: 'vscode-daoli', version: '0.2.0' },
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
      // Server -> client request: none are expected from `daoli/lsp.py`.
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
    // Full sync (`textDocumentSync: 1`).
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

let client = null;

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

function activate(context) {
  const output = vscode.window.createOutputChannel('见道 · Daoli LSP');
  const diagnostics = vscode.languages.createDiagnosticCollection('daoli');
  client = new DaoliLspClient(output, diagnostics);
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

  if (lspEnabled()) client.start();
}

function deactivate() {
  const c = client;
  client = null;
  return c ? c.stop() : undefined;
}

module.exports = { activate, deactivate };
