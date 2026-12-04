# 2026-12-04 — Real-World Empirical Falsification (`Option C`) & Classical Chinese Pluralism

- **Date / Time:** `2026-12-04T19:38:46+07:00`
- **Speaker:** Yongxu Ren
- **Context:** Following convergence of `CGG1` (`order: 148`), `CGG2` (`order: 149`), and `CGG3` (`order: 150`) on local `main`, and the assistant's candid gap analysis identifying three next fronts (Option A compiler/runtime fusion, Option B Lean mathematical unification + `W_OTHER`/Mathlib walls, Option C real-world NL + AgentDojo + live LLM adversarial falsification), Ren directed execution of **Option C** first—with an explicit epistemic warning against treating Classical Chinese (`古文`) glyphs or CGG's current glyph assignments as "absolutely right," and instructing us to collide hard with real-world texts and models *before* editing core code so we find the best structural fixes from a global view.

## Verbatim User Words

> 好主意，我觉得你应该开始推进。同时，即使是古中文的符号，即使是我们认为它可能已经收敛到了这上面，它和古人在写作的时候表达和理解都有关系，所以说我们不要说古文就绝对是对的。在这个过程中，我们或许参考不同的古文的时候，也可以看到不同的意思和不同的表达、不同的语法。所以说就目前来讲，还不用先完全的开始改，但是我们应该开始硬碰硬，把这几个事情都做好，并且找到最好的改的方法。就是先有这个全局意识，然后再开始执行。

## Operational Takeaways Recorded for Row `CGG4`

1. **No premature core edits:** Keep core `Becoming.*`, `CognitiveGrammar.*`, `CognitiveSubstrate.*`, `CognitiveGrammarAlignment.*`, `daoli-wasm/`, and `tools/daoli.py` untouched while `CGG4` runs its full empirical falsification battery (`hard collision` / `硬碰硬`).
2. **Pluralistic Classical Chinese stance (Firewall against glyph absolutism):** Classical Chinese usage reflects how specific historical authors expressed and understood concepts within diverse grammatical patterns (`意动`, `使动`, `兼语`, `互文`, `宾语前置`, `名作动`, `否定作用域`, `反讽`) and philosophical schools (Daoism, Confucianism, Mohism, Legalism, Strategists, Yizhuan). Never treat CGG's current frozen glyph dictionary as canonical over ancient authors; explicitly expose divergences to design the cleanest generalization.
3. **Global-first diagnosis before refactoring:** Complete all three real-world battle fronts (authentic NL + multi-tradition Classical Chinese + blind cross-model back-translation, real 320 AgentDojo + 30 Haiku trajectory replay, and live cross-model adversarial red-teaming), then synthesize the exact empirical walls into a prioritized refactor roadmap feeding Options A, B, and Tier-3 Rosetta design.

---

## Follow-Up Directive (`2026-12-04T20:27:48+07:00`)

Following completion of the pre-registered `Option C` empirical falsification battery (`CGG4` on local `main` @ `b896703999`), Ren asked to check what sibling sessions are already advancing and split the work:

> 都要做。我不确定现在其他的 session 有没有在做，你先看一下。然后我建议你继续推进数学底座，然后把其他的两项交给其他的 session 来完成。

### Worktree Allocation Verified Before Starting `CGG4-B`
- `CGG2` (`e8415f5f`) actively completing Option B Part 1 (`SemiringFieldFiber`, `ComputationFiber`, `KernelUnification.lean`, `HostBridge.lean`, `125`-theorem v4 benchmark) under `experiments/cognitive-grammar-dissection/**`.
- `tw-m3-lean` actively working on `becoming/Becoming/*.lean`; `tw-m6b-rosetta` actively editing `tools/daoli.py` & `tools/research/gate.py`.
- **`CGG4-B` (`antigravity/cgg4-empirical-falsification-20261204`)** therefore builds the disjoint, `Init`-only `0`-axiom Lean 4 package **`CognitiveEmpiricalFoundations`** under `experiments/cgg-empirical-falsification/lean/` formalizing the 4 empirically discovered mathematical breakthroughs from `Option C` (`SemanticBinding`, `SignedFirewall`, `CrossTurnProvenance`, `PluralClassicalGrammar`) plus self-contained handoff briefs for `CGG1` (Option A compiler/WASM), `tw-m6b-rosetta`/`PRC2` (Tier-3 Rosetta), and `CGG2` (Option B integration), queued cleanly for `HC1`.

