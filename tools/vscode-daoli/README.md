# Seeing the Way · 见道 — local VS Code extension (`0.2.0`)

Editor support for Unified `文 1.0` and the full-sentence Chinese semantic compiler, offline. There are no npm packages and no install step. `extension.js` uses only Node built-ins (`child_process`, `path`) and the `vscode` API.

- **Highlighting** for `.wen`, `.daoli` and `.dl` files covers:
  - strata tags (`[S1]`, `[S2]`, `[S3@7]`, `[U]`, `[理]`, `[用]`, `[向]`, `[读]`);
  - 文 / 中文 / EN declarations and tactics, including M5.3 `引/构/类/例/算/化/得/链` and `import/struct/class/instance/smt/simp/have/calc`;
  - classical particles (`若 则 故 必 诚 未 已 虽 然 而 以 为 者 也 彼 己 不 非`);
  - integers and exact `p/q` rationals, strings (`"…"`, `「…」`, `『…』`), and comments (`//`, `--`, `/* */`).
- **Language server** — a JSON-RPC 2.0 client for [`daoli/lsp.py`](../../daoli/lsp.py), started as `<daoli.pythonPath> -B -O <daoli.cliPath> lsp --stdio`. It provides:
  - **Diagnostics.** Firewall 2 and compile errors show as Error. Rule 2 `依然未知` glyphs show as Information: they stay unknown, and are never treated as deadwood.
  - **Hover.** Stratum and register, `OperatorKind → ConstId`, the role projection, the `VerbSchema`, and the Rule 2 status.
  - **Document symbols.** `X者，Y也` definitions appear as Function; claims appear as Variable.

## Install (local only)

Symlink the folder into your extensions directory, then reload VS Code:

```sh
ln -s "$PWD/tools/vscode-daoli" ~/.vscode/extensions/daoli-local.daoli-seeing-the-way-0.2.0
```

To try it without installing, open a development host:

```sh
code --extensionDevelopmentPath="$PWD/tools/vscode-daoli" .
```

`code --install-extension <file>.vsix` also works, but only with a `.vsix` you packaged locally. Packaging needs `vsce`, which is an npm tool, so the symlink above is the zero-npm route.

## Use

Open the repository root as the workspace, then open any `.wen` / `.daoli` / `.dl` file. Write each sentence on its own line, or end it with `。！？；`. For example:

```
外推则坠。
遮者，使彼以为开而实闭也。
鲲。
```

The server runs `daoli.semantic_compiler` sentence by sentence. Its output appears in the *Problems* panel, on hover, and in *Outline*. Server logs go to the output channel **见道 · Daoli LSP**. Run **Daoli: Restart 見道 LSP Server** after you change Python or the compiler.

| Setting | Default | Meaning |
| :--- | :--- | :--- |
| `daoli.enableLsp` | `true` | Start the server |
| `daoli.pythonPath` | `python3` | Python 3.11+ interpreter |
| `daoli.cliPath` | `tools/daoli.py` | Resolved against the first workspace folder when relative |
| `daoli.school` | `""` | `daodejing` / `mozi` / `zhidao`; forwarded as `initializationOptions.school` and `DAOLI_SCHOOL`. The 0.1.0 server ignores it for now |

Check the client's syntax with `node --check tools/vscode-daoli/extension.js`.

A diagnostic is a finding about the text you wrote, not about the world. A finite check never certifies an eternal premise (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), and dynamics never entail an orientation (`独 ⊭`).
