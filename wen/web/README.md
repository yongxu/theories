# 活文工作台 · Offline Living Wen Workbench

> **纯离线、零导入、零浮点、零遥测的浏览端工作台：照见两段表达的结构同异，运行自托管验证核，改证明证书 1 比特即拒收。**  
> **An offline, zero-import, zero-float, zero-telemetry browser workbench for structural comparison, self-hosted verification, and 1-bit tamper rejection.**

- **Default landing view (`ZH / EN` live toggle):** a calm **3-Screen Living Workbench** designed for direct inspection without specialist jargon.
- **Thin Offline 4-View Unified Workbench ([`workbench.html`](workbench.html)):** unifies **文** Author & Compare (`daoli_wen_native_wasm` Ops 1/2/3), **懂** Understand & Shift (`daoli_wen_native_wasm` Op 4), **隔** Runtime AirGap (`daoli_verdict_wasm` + `daoli_seed_wasm`), and **镜** Typed Receipt Inspector (offline WebCrypto SHA-256), with a read-only drawer linking all 12 frozen single-topic demos untouched.
- **Specialist Audit Workbench (top-right toggle):** preserves all 9 low-level proof, elaboration, SMT, monitoring, live compiler, semantic abduction, and Rosetta tabs behind a single toggle.
- **Two permanent firewalls:** `验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`) · `独 ⊭` (`NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`).

---

## 本地运行 · Local Quickstart

在仓库根运行 `node --no-maglev wen/web/serve_local.mjs`。下面几页只需静态文件。

**从自己的一句话起笔。** 打开[起笔](http://127.0.0.1:8787/write.html)或[接着写录音例子](http://127.0.0.1:8787/write.html?example=studio)。先核实下午那场有没有录下来，再看补上的条件能不能去掉，场务当时又能看见什么。[怎样把正文和材料交给下一人](../examples/in-use/README.md#writing)。

**只够问两次，先问什么？** 试试[去哪个馆取书](http://127.0.0.1:8787/write.html?example=library#ask)。把第一问换成「东馆开门」，看看多花的一问在哪里。也可以取消勾选「书留在东馆」，找出再怎么问也分不开的两件事。[原句只有一个反例，旧问法为什么错了两次？](../examples/in-use/README.md#ask)

**旧条件全一样，两个结果却相反。** 打开[缺的那一问](http://127.0.0.1:8787/trace.html)，试把表单开头两项对调，让本机用两种办法读取。把找出的区别另写成一句，再回到起笔核对。[只多问一项，什么才算够？](../examples/in-use/README.md#distinction)

**两个“填”，哪一个要说清？** 在[名与实](http://127.0.0.1:8787/words.html)写「填西馆，填东馆，读首项。」改问末项，再试试允许删末项。看哪些地方可以保留口语，哪些地方要拆开，下载新词和让它们分开的反例。[原来的词还能用到哪里？](../examples/in-use/README.md#words)

**用刚造的字写下一个字。** 在[用字写字](http://127.0.0.1:8787/letters.html)从两东、两西抽出「叠」，用「叠」写「四东」。点「看完整例子」，再放开「还可删末项」。[哪条结论得改口，哪条只需换个证明？](../examples/in-use/README.md#letters)

**同一个字，换个地方用。** 在[同字异用](http://127.0.0.1:8787/across.html)把四东交给三拍、四拍和卡盒，再给灯加一个检修位。把「叠」交给「叠」，或试着造一个「三叠」。[原来的五问都对，为什么还要补第六问？](../examples/in-use/README.md#across)

**同一条理，怎样用文言、数学和英文写？** 在[一义数书](http://127.0.0.1:8787/art.html)对读两稿，倒转 ∘ 的约定，看哪两问会改判。此页需[构建本地读写核](../crates/daoli-wen-skin/ART.zh.md#本机复算)。

**换篇后还能认出原来的字吗？** 到[原字与新用](http://127.0.0.1:8787/art.html?example=carry)看「收」怎样把清空留作空位。把第二步多做一遍，终态没变，回填时哪条证据会挡住？另选「再算」，只改上篇的增量，看下篇是否跟着变。见[原例和独立续篇](../crates/daoli-wen-skin/ART.zh.md#carry)。

**两个人拿到同一份字义，能各自决定怎样读吗？** 打开[句读之辨](http://127.0.0.1:8787/art.html?example=reading)。先看「连先」和「夹先」怎样读同一句，再从「字义」亲自续写。见[定读、问读和一处会改变旧证的括号](../crates/daoli-wen-skin/ART.zh.md#reading)。

**能不能自己造一句话、一种推法？** 在[自立句法](http://127.0.0.1:8787/art.html?example=rules)读「乙能消甲」，接写下一篇，再把前提拿掉。看原证在哪一步停住，能否找到反例。见[句式、推式及跨篇核验](../crates/daoli-wen-skin/ART.zh.md#rules)。

**复之又复，所得之法还能再用吗？** 从[原文四句](http://127.0.0.1:8787/art.html?example=make)另起续稿。点「两读」交换复与参的定义，或到「留空」把 □ 挪到另一边。见[写法与两篇核验](../crates/daoli-wen-skin/ART.zh.md#make)。

**易其次，得几何？** 在[增与倍](http://127.0.0.1:8787/art.html?example=order)把起数从三改成一。两稿原来每一步都一样，这次哪一步先分开？[「其」的所指和「凡数」的证明](../crates/daoli-wen-skin/ART.zh.md#order)与上页共用同一读写核。

**先不告诉它问法。** 在[从记录认理](http://127.0.0.1:8787/reason.html)试答一次，再看第十次试播。展开“它们会不会一起错”，试着用一次反答推翻整组解释。[哪些区别从记录就能看出来？](../examples/in-use/README.md#discovery)

**把问法取个名字，换一件事再用。** 打开[一名两用](http://127.0.0.1:8787/method.html)，把取书的问法带到录音室。先用四次试播找两种都行的接法，再看换哪一次读数才分得开。[九次都答对，第十次为什么错了？](../examples/in-use/README.md#method)

**想先试两块门牌？** 打开 `http://127.0.0.1:8787/reading.html`。[动手补一行](../../docs/design/REASON-IN-USE.zh.md#try)，把两版记录带到下一位读者手里。

**让下一人改你的改判。** 打开 [复核与交接](http://127.0.0.1:8787/revision.html)。先记初判。选「先自己查」，逐行展开材料，写下判断再看反例。或直接看取件、一次真实引文移位或两席旧票的结果。试试乙撤回后重送旧票，再让甲丙独立同意。[乙只想去名，还是希望甲丙也等一等？](../../docs/design/CONCERN-AND-REVISION.zh.md#pause) 暂缓前后各导出一份记录，换人打开比较。也可[试算只解除某一席后还差什么](../../docs/design/CONCERN-AND-REVISION.zh.md#review-continuation)，下载本稿的《文》证明。见[操作、文件和复算范围](../../docs/design/CONCERN-AND-REVISION.zh.md#review)。

**前人改了主意，遗漏还查得回来吗？** [接手取件记录](http://127.0.0.1:8787/revision.html?example=handoff)，先独立判断。展开「改判经过」的第 1 轮，依次打开第 2 稿的两份自述，点「复核『下一步』这句话」。可把其中一句放进编辑框，另存新稿后仍等丙解除暂缓。单句文件不带暂缓，同一事项请导出记录。[复核范围和下一次检验](../../docs/design/CONCERN-AND-REVISION.zh.md#keep-choices)

**用之前再查一次。** 在[使用前复核](http://127.0.0.1:8787/use.html)看两处真实引文，试着只停下移位的一处。再看[删去的反例](http://127.0.0.1:8787/use.html?example=deleted)，取回五行原稿。首次缺行就保留原清单，只有旧表线索时先找原件。也可以选本机清单和新材料，见[复算方法和适用范围](../../docs/design/CONCERN-AND-REVISION.zh.md#at-use)。

**回到《原问审计》。** [独 ⊭ 当年指向哪里？](http://127.0.0.1:8787/citations.html) 选择一处，展开旧行号在新版中的内容，勾选后可下载 Markdown 摘录。再试[票数够就能撤销吗？](http://127.0.0.1:8787/revision.html?example=brake) 分别只展开第 4 行或第 3 行，[看看哪些读数足以推翻原句](../../docs/design/CONCERN-AND-REVISION.zh.md#before-verdict)。见[历史原件、勘误与复算](../../docs/design/CONCERN-AND-REVISION.zh.md#named-citations)。

**试一句「只要」或「只有」。** 打开 `http://127.0.0.1:8787/reading.html?example=pickup&lang=zh&claim=1`，先看哪两行推翻了「只要码有效，现在就能取件」。换成「只有」再看同一行。也可以点「从原话新建」，把自己的问题和想核对的一句话写进去。见[三种写法、导出和复核](../examples/in-use/README.md#claim)。

**两句话都说得通，怎样分清？** 展开「两种说法，怎样才能分清？」。让乙句也选「只要」，多勾「已到站」。先放到原表试想，再看现表哪一行有了答案。新建时也可「分步写」，由你选定条件和方向。[取件对照](../examples/in-use/README.md#claim)一步步说明怎样试。

**看消息早到一分钟有什么用。** 打开 `http://127.0.0.1:8787/reading.html?example=rehearsal&order=1&lang=zh`。同一张表可以逐行各选、事先统一选，或按早晚两种次序选择。另试 `?example=adapter&order=1&lang=zh`，电脑与投影仪两端都得清楚。再展开「回信的人能照实回答吗？」，试试只看电脑接口的人能不能答出投影接口。见[四种问法与复核](../examples/in-use/README.md#order)。

还可在 [换一处，再看](reading.html) 里试这两句。

- **自助取件**（`?example=pickup`）先只看码。件还没到、柜机停用，码都可能有效。按提示补上读数，再点「换个问法」，改问「今天关门前能取吗？」。假设下午能补码，把「旧码过期」这一行填成「是」，对比同一行原先的「否」。
- **订排练时间**（`?example=rehearsal`）先看早、中、晚分别被哪份名单排除。点「＋ 早上能排练」，看甲、丙怎样共用早上。这个办法要在订场前就能问到可靠的回答。把当前表留作对照，再加只在晚上有空的名单丁，填「早上能排练」为「否」。旧选择中午在丁上失败，改订晚上能同时照顾乙和丁。

点「自己提问」或「自己选行动」，先存原话，再改清楚谁在何时需要知道什么。每次「换个问法」都会把当前表留作原表，清空新问题的答案。要保留更早的对照，请先导出。另有[两句对应的《文》证明](../examples/in-use/README.md)，由人写出各自的前提。

The [editable reading table](reading.html) works without WASM. Start the server above, add a case, choose the signals available to the observer, then export both versions. Run `python3 -B -m mirror reading --input-json wen/web/reading-doors.json` on the sample or substitute your exported file. To replay with Lean as well, see [ReadingFromWen](../bridges/README.md).

On a fresh clone, build the local WebAssembly bundles once from source using the authoritative Dual-WASM bootstrap (matching `.github/workflows/ci.yml`; the frozen micro-kernel `wen/web/dist/daoli_kernel_wasm.wasm` is tracked verbatim in Git and preserved untouched):

```bash
# 1. Build the 8 zero-import/zero-float WASM crates (incl. daoli-seed-wasm and Lock A daoli-verdict-wasm) and assemble wen/web/dist/
cargo build --manifest-path wen/Cargo.toml --release --target wasm32-unknown-unknown \
  -p daoli-kernel-wasm -p daoli-core-wasm -p daoli-stage0-wasm \
  -p daoli-elab-wasm -p daoli-smt-wasm -p daoli-cgg-wasm -p daoli-seed-wasm -p daoli-verdict-wasm
node --no-maglev wen/web/copy_wasm.mjs

# 2. Test the promoted native M2/M3 Wen engine (daoli-wen-m0) and decoupled Lock A micro-kernel (daoli-verdict-wasm)
cargo test --manifest-path wen/Cargo.toml -p daoli-wen-m0 -p daoli-verdict-wasm

# Optional: rebuild archived Wen 3.0 self-hosted compiler stage2 == stage3 (wen-stage2.wasm)
# node --no-maglev wen/tests/test_bootstrap_phase4b.mjs && node --no-maglev wen/web/copy_wasm.mjs

# Legacy (C) daoli-wen4-exec (demoted in Phase C-1 and archived in Phase C-2 under
# wen/history/wen4-archive/daoli-wen4-exec/; no longer in CI, mirror Lock A, or run_wen4_all.mjs):
# cargo run --release --manifest-path wen/history/wen4-archive/daoli-wen4-exec/Cargo.toml --bin emit_wen4_dist
# node --no-maglev wen/history/wen4-archive/daoli-wen4-exec/tests/verify_stage2_stage3.mjs
```

Serve `wen/web/` on loopback (`127.0.0.1`, default port `8787`, strict Content-Security-Policy with zero external requests):

```bash
node --no-maglev wen/web/serve_local.mjs
# Open http://127.0.0.1:8787/
# Custom port: PORT=8790 node --no-maglev wen/web/serve_local.mjs
```

Refresh compiled WebAssembly bundles in `wen/web/dist/` after editing `.wen` or Rust crates (`copy_wasm.mjs` preserves an intact tracked frozen micro-kernel `daoli_kernel_wasm.wasm`):

```bash
node --no-maglev wen/web/copy_wasm.mjs
```

---

## 主工作台三屏 · Three Primary Screens

1. **`一 · 问境与同异之镜` (Ask & Compare — Situation Mirror)**  
   Compare two graphs and inspect their sources. Editing either side retires the current result. If only the wording changed, review its link to the skeleton before comparing again. A kernel check covers the structural mapping. Satisfiability and the meaning of the original sentences need separate evidence.
2. **`二 · 自证之经` (Self-Verifying Canon)**  
   Inspect the six open, data-driven parent laws (`观盲`, `存耗`, `合阻`, `展开`, `缝环`, `验界`), verify the self-hosted zero-import/zero-float `wen-sitop.wasm` module, and cross-check proof certificates against the frozen micro-kernel `daoli_kernel_wasm.wasm`.
3. **`三 · 立言 · 实证 · 敞镜` (Orientation, Empirical Record & Open Mirror)**  
   Connects the formal workbench directly to the open normative stance ([`../../THEWAY.md`](../../THEWAY.md)), empirical record, and daily human–AI mirror ([`../../mirror/README.md`](../../mirror/README.md)).

### Specialist Audit Workbench (`专业审计模式 / Audit Workbench`)

Click the top-right toggle to inspect all 9 specialist tabs:
`证 · Prove` · `文 · Three surfaces` · `公 · Dual referee` · `索 · Symbolic SMT` · `监 · Observe & refute` · `行 · Live compiler` · `语 · Semantic CGG` · `镜 · 文言反推` · `典 · Rosetta & Kernel`.

<a id="countdown-preview"></a>
### Zero-Story `04c` Seed Workbench ([`seed_workbench.html`](seed_workbench.html)) & Wen 4.0 Workbench ([`wen4_workbench.html`](wen4_workbench.html))

打开[运轨预览](http://127.0.0.1:8787/wen4_workbench.html)，选「运·算器历步」，输入 10 和 2。现储从 10 到 8、6、4、2，最后一步返回 4。预览步数改为 4 时应暂停，改为 5 时才见返回值。换「运·更相减损运」，48、18、32 返回 6。把「返左器」改为「返零」，应明确拒绝预览。程序的限燃耗尽可能返回「缺」，预览步数用尽只表示还没看完。

纯 JavaScript 只认这两份原例。Seed 另能识别限定格式的改名，内部缩进也参与识别。旧二进制缺少程序说明时请在仓库根重新构建，刷新页面。[接口与证明范围](../README.md#countdown)。

```sh
cargo build --locked --manifest-path wen/Cargo.toml -p daoli-seed-wasm --release --target wasm32-unknown-unknown
cp wen/target/wasm32-unknown-unknown/release/daoli_seed_wasm.wasm wen/web/dist/
```

Coexists cleanly alongside the default 3-Screen Living Workbench (`index.html` / `living_workbench.mjs` untouched). Served at `http://127.0.0.1:8787/seed_workbench.html` under the same strict zero-external-URL CSP (`0` `innerHTML`, `0` inline styles, `0` hardcoded story rules), powered by `daoli_seed_wasm.wasm` (`277,600 B`, `0` imports, `0` floats, `canon_version: "04c-first-principles"` — refreshed by `node --no-maglev wen/web/copy_wasm.mjs` while keeping frozen `daoli_kernel_wasm.wasm` untouched), and paired with [`../bridge/seed_bridge.py`](../bridge/seed_bridge.py) (`205` LOC), `0`-TCB exact-`Fraction` replayer [`../referee-py/wen_witness_replay.py`](../referee-py/wen_witness_replay.py) (`197` LOC), and standalone `0`-axiom proof [`../proofs/SeedMachineSoundness.lean`](../proofs/SeedMachineSoundness.lean) (`72` theorems, `282/282` `[]`). Bracketless Wen 4.0 inspection is served alongside at [`wen4_workbench.html`](wen4_workbench.html).

### 诚实双账本与 Phase C-1/C-2 引擎切换 · Honest Ledgers & Phase C-1/C-2 Engine Transition

- **Native M2/M3 engine & Lock A decoupling:** [`daoli-wen-m0`](../crates/daoli-wen-m0/src/lib.rs) is promoted as the primary native M2/M3 engine in CI and `run_wen4_all.mjs`, while [`daoli-verdict-wasm`](../crates/daoli-verdict-wasm/src/lib.rs) (`daoli_verdict_wasm.wasm`) decouples `mirror/wen4_bridge.py` Lock A from `(C)` `wen4_compiler_stage2.wasm` (`daoli-wen4-exec`). In Phase C-2, `(C)` `daoli-wen4-exec`, `wen4-kernel/`, and `wen4-compiler/` are archived into [`../history/wen4-archive/`](../history/wen4-archive/README.md) (`refs/salvage/wen4-c2-pre-retirement-20261218`), and `(C)` `daoli-wen4-elab` is moved behind `--with-legacy-wen4-elab` in [`../tests/run_wen4_all.mjs`](../tests/run_wen4_all.mjs).
- **Statement fidelity ([`../spec/statement_fidelity_ledger.json`](../spec/statement_fidelity_ledger.json)):** All 6 `wen4-kernel/` (`75` routines) and 6 `wen4-compiler/` (`141` routines) modules parsed cleanly with **`0/6` syntax failures** (`daoli-wen4-elab`). Across the full checked corpus, **`84` theorems** are honestly typed (`checks_the_written_sentence`), while **`172` statements remain unformalised** (`148` skeletons + `24` templates) and stay explicitly tracked rather than inflated.
- **Execution drops & live WASM budget witnesses ([`../spec/exec_noop_ledger.json`](../spec/exec_noop_ledger.json)):** Legacy `(C)` `daoli-wen4-exec` repairs (`求…为…`, call-statements, and `若…即返…`) reduced silent `立运曰` drops from **`458` to `434`** (`wen4-kernel`: `37.37% → 34.12%`, `260/762` clauses; `wen4-compiler`: `174/3230` = `5.39%`). Archived 6-file `wen4-kernel/` WASM32 behavioral trace tests ([`../history/wen4-archive/daoli-wen4-exec/tests/kernel_clause_trace.rs`](../history/wen4-archive/daoli-wen4-exec/tests/kernel_clause_trace.rs)) remain preserved in `wen/history/wen4-archive/`, while the historical kernel drops stay openly recorded in the ledger.

---

## 离线无头验证 · Headless Verification Suites

Run from the repository root (`EXACT_LEAN=0` keeps Lean out of the loop):

```bash
# Archived Wen 3.0 stage2 == stage3 (wen-stage2.wasm) & wen-sitop.wasm zero-import/zero-float ABI
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/history/wen3-archive/wen-sitop/verify_wen_sitop.py
node --no-maglev wen/tests/test_wen_sitop_wasm.mjs

# Native M2/M3 engine & decoupled Lock A WASM micro-kernel (promoted in Phase C-1)
cargo test --manifest-path wen/Cargo.toml -p daoli-wen-m0 -p daoli-verdict-wasm
node --no-maglev wen/tests/run_wen4_all.mjs --only cargo-test-daoli-wen-m0-and-verdict

# Archived (C) daoli-wen4-exec checks (moved to wen/history/wen4-archive/daoli-wen4-exec/ in Phase C-2)
# node --no-maglev wen/history/wen4-archive/daoli-wen4-exec/tests/verify_stage2_stage3.mjs
# cargo test --manifest-path wen/history/wen4-archive/daoli-wen4-exec/Cargo.toml --test kernel_clause_trace

# Unified Situation Mirror CLI (26 golden vectors + 6 tamper controls)
node --no-maglev wen/scripts/sitop_cli.mjs demo --engine wen-sitop
node --no-maglev wen/scripts/sitop_cli.mjs tamper-check --engine wen-sitop
node --no-maglev wen/tests/test_sitop_cli.mjs

# All 5 browser/worker E2E suites (3-screen Living Workbench + 9 specialist audit tabs)
node --no-maglev wen/tests/test_web_ide_living_v1.mjs
node --no-maglev wen/tests/test_web_ide_v1.mjs
node --no-maglev wen/tests/test_web_ide_v2.mjs
node --no-maglev wen/tests/test_web_ide_wen3.mjs
node --no-maglev wen/tests/test_web_ide_wenli_abduce.mjs
# Converged 04c-first-principles Seed Engine 7-Gate, 12/12 blind holdout, Seed Workbench & Python bridge/replayer suites
cargo test --manifest-path wen/Cargo.toml -p daoli-seed
node --no-maglev wen/tests/run_wen4_all.mjs --only m6-zero-western-gate
node --no-maglev wen/tests/test_seed_engine_7gates.mjs --require-wasm
node --no-maglev wen/tests/test_gate7_holdout.mjs
node --no-maglev wen/tests/test_seed_workbench.mjs
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/bridge/test_seed_bridge_and_replayer.py
```

A kernel check verifies the lowered formal term only; it never certifies the open world (`验 ⊭`), and dynamics never entail a normative choice (`独 ⊭`).

See also: [Root Overview](../../README.md) · [Full-Picture Docs Map](../../docs/README.md) · [Alignment Ledger](../../docs/LOOP.md) · [Lean Bridges](../bridges/README.md) · [Language Guide](../LANGUAGE.md) · [Golden Vectors](../spec/wenli_sitop_golden_v1.json) · [Open Mirror](../../mirror/README.md) · [Living Essay](../../docs/LIVING-SEED.zh.md) · [Open Normative Stance](../../THEWAY.md)
