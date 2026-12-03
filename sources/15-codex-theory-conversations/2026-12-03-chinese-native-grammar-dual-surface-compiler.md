# Chinese-Native Combinatorial Grammar, Dual-Surface Compiler & Parallel Acceleration (`PRC2`)

3 December 2026, ~13:30–15:08 WIB, Antigravity Desktop chat in `/Users/ren/theories` (conversation `fd47cb26-1687-4106-b0ca-f9bcafac159d`). Ren's Chinese messages are verbatim; AI reading is separated below.

## Verbatim messages from Ren

### Message 1 — Auditing Chinese character & compound grammar (`AB` vs `BA`) across Lean proofs

> 很多lean我们证明用的字 - 尤其是双字和一些其他使用 - 明显不符合文法，让我给你举个例子，在中文中，蜜蜂和蜂蜜，牛奶奶牛 - 意思是不一样的（忘记具体例子了，但是有很多明显有对中文理解的问题），但是你在语法和字组合中好像没有考虑字a+字b的 ab/ba的组合规律
>
> 能帮我看一看并且把它们找出来吗

### Message 2 — Root-cause remediation, formal rule-violating examples, and compiler design

> 菲佐，请计划一下如何根治这些问题，然后如何让形式违反法则的例子。这也是我们的编辑需要去考虑的一个问题。

> transcription有点问题 - 我想说，这个也是我们思考和设计编译器必须考虑的问题

### Message 3 — Multi-agent review, tradeoffs, and identifying the most elegant architecture

> 请仔细 review 一下这个 plan, 同时用其他的 agents 也探索一下有没有更好的方案， tradeoff是什么，什么是最优雅的

### Message 4 — Identifying English grammar & phonetic-logic bias

> 我觉得你好像字用英文语法和语音逻辑在研究文法应该是什么样的 - 只是我的感觉，有着改之无则加勉

### Message 5 — Formalizing intrinsic Chinese combinatorial laws & dual-compatible surface syntax

> 没错没错，是这个意思，然后再思考一遍。最好的编译器的结构是什么？尽可能地把所有的规则都形式化，而不是一个一个例子的加上去。然后找到内在深层的这些字的原生组合的规律。然后类型与角色的标记这些也很重要，甚至说这些我们可以接受两种，一种是使用数学符号，另外一种是使用中文原生精准骨架。我们可以让他们同时都兼容。

### Message 6 — Checking whether to rewrite directly into Rust→WASM + self-hosted `文`

> 同时，我想知道我们是否应该直接采取这个策略重写：
> [pasted Phase 4 proposal: Rust micro-kernel + self-hosted 4-channel `文` compiler → pure `wasm32` browser-native + Lean 4 dual referee]

### Message 7 — Endorsing staged Stage -1 → Phase 4A (Rust→WASM) → Phase 4B (demand-driven self-hosting) and inspecting `PRC1` for parallel execution

> 好的，我认可你的判断。你也看一下现在编译器开发的那个 session 进展如何了，然后找一个最优的可以并行化快速推进的方式，然后把最优的这个路径再思考得更完备一点，然后我们就可以开始了。

### Message 8 (~15:08 WIB) — Go-ahead for parallel execution with direct cross-session messaging & heavy Astra usage

> 好的，开始吧。如果需要，你可以直接与其他 session 发消息，不需要我顺手提醒。这个工作非常非常之重要，请认真完成。同时，多开一些其他的 agents 去确保我们在计划和执行上都做得完备。同时，采用并行化进展，然后快速地推动。可以多使用一些 Astra，我们有很多 Astra 的 token。

## AI reading (not Ren's words)

- Establishes board row `PRC2` (`_process/board/rows/PRC2.md`, `order: 129`) running in parallel with active row `PRC1` (`antigravity/prc1-compiler-20261203`, `.claude/worktrees/prc1-compiler`) under strict file-disjointness (Board Rule 10) and local-only discipline (`AGENTS.md` Rule 7):
  1. **Swimlane 1 (immediate parallel worktree `.claude/worktrees/prc2-zh-grammar`, branch `antigravity/prc2-zh-grammar-20261203`, zero overlap with `PRC1`):** Build a pure frozen-ADT, Rust/WASM-portable formal Chinese combinatorial & dual-surface grammar kernel (`experiments/guarded-alignment-runtime/guarded_alignment/zh_grammar.py`) formalizing (a) intrinsic mathematical kinds & directional role slots (`体 / 量_计 / 量_标 / 相 / 相_果 / 用`), (b) the 5-combinator native construction algebra (`▷ 偏正, ⊳ 述宾, ⊢ 主谓, ⇝ 述补, ∥ 并列`) and Construction Uniqueness Law (`|Parses_Γ(A, B)| ∈ {0, 1, ≥2}`), (c) typed Chinese native functional constructors (`之 / 所 / 者 / 以 / 于 / 自…至… / 沿 / 若…则… / 凡 / 有 / 且 / 与 / 而 / 或 / 不 / 非 / 无 / 互为充要 / 不逾 / 逾 / 不及 / 同于`) and 3-line aspectual reduplication law, and (d) isomorphic dual surfaces (**Math Symbolic Surface ⇄ Chinese Native Grammatical Skeleton**, plus mixed authoring) lowering to one canonical role-typed IR; freeze language-neutral golden differential oracle (`zh_grammar_golden_v1.json`) and `-B -O` `F1–F8` + Positive Gold Corpus suite (`test_zh_grammar.py`); and repair the reversed ledger formula (`Δ储 ≤ 补 - 耗`) and defective `compounds` in `theories/becoming/results/data/daoli-glyph-dag.json` (plus generated `DAOLI-*.zh.md`).
  2. **Direct peer coordination with `PRC1`:** Notify `PRC1` orchestrator (`c53d2222-a905-46fa-85ef-b7e24b8f14f9`) and `sub_orch_m3` (`c11919a8-f916-4fdc-98fe-3c98d9ecd369`) of the 3 verified live bugs in `prc_surface.py` (`:1172` missing `(q,L)` role transposition, `:1752` `lower_surface` dropping authored bodies, `:276` silent alias shadowing) and our disjoint `PRC2` plan so Swimlane 2B can stack cleanly onto `PRC1`'s frozen commit tip.
  3. **Endgame staging:** Freeze Stage -1 (Python + Lean 4 oracle with `20+5+5` and `F1–F8` green) → Phase 4A (Rust → pure `wasm32` browser-native engine differential-tested against Stage -1 JSON oracle, pending Ren's authorization for local Rust toolchain install) → Phase 4B (demand-driven upgrade to 5-primitive dependent micro-kernel + self-hosted `文` with permanent dual independent referees).
