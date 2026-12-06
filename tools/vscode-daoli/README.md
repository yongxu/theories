# Seeing the Way · 见道 — local VS Code extension (`0.3.0`)

Editor support for Unified `文 1.0` and the full-sentence Chinese semantic compiler, plus non-conflicting `.lean` sidekick commands offline. Zero npm packages and zero install step: `extension.js` uses only Node built-ins (`child_process`, `fs`, `path`) and the `vscode` API.

- **Never overrides `leanprover.lean4` on `.lean` files:** `daoli` language registration, TextMate grammar, and `daoli lsp --stdio` attach strictly to `.wen`, `.daoli`, and `.dl` files.
- **Highlighting & LSP** for `.wen`, `.daoli` and `.dl` files:
  - strata tags (`[S1]`, `[S2]`, `[S3@7]`, `[U]`, `[理]`, `[用]`, `[向]`, `[读]`), 文 / 中文 / EN declarations, classical particles, exact `p/q` rationals;
  - diagnostics (`E-FW2-*` Error, Rule 2 `依然未知` Information), hover, document symbols, and `daoli.verifyKernel`.
- **Non-conflicting `.lean` & workspace sidekick commands** (wired to persistent `daoli-wasm/runtime/daoli_host.mjs` & `spec/dist/hover_docs.json`):
  - **`Daoli: Parse 中文 语 at Cursor`** (`daoli.parseYuAtCursor`): invokes `daoli-cgg` `Op 15` when available (failing gracefully if `daoli_cgg_wasm.wasm` or `Op 15` is unavailable) and offers Lean `读` (`[U]`) or `文 / 律` (`[S1]`) skeleton insertion at cursor.
  - **`Daoli: Verify .dcert in daoli-kernel v1.1 WASM`** (`daoli.verifyDcertFile`): verifies a binary `.dcert` + `.goal.dcert` pair via `daoli-kernel` v1.1 `op 5` (`OP_VERIFY_DCERT_BUDGETED`) with `op 4` ceilings.
  - **`Daoli: Lookup 道理 Rosetta`** (`daoli.lookupRosetta`): searches `spec/dist/hover_docs.json` offline across `文` / `中文` / `ASCII` surfaces, stratum, and fiber.

## Install (local only)

Symlink the folder into your extensions directory, then reload VS Code:

```sh
ln -s "$PWD/tools/vscode-daoli" ~/.vscode/extensions/daoli-local.daoli-seeing-the-way-0.3.0
```

To try it without installing, open a development host:

```sh
code --extensionDevelopmentPath="$PWD/tools/vscode-daoli" .
```

## Check

```sh
node --check tools/vscode-daoli/extension.js
node --test tools/vscode-daoli/test_extension.mjs
```

A diagnostic is a finding about the text you wrote, not about the world. A finite check never certifies an eternal premise (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), and dynamics never entail an orientation (`独 ⊭`).
