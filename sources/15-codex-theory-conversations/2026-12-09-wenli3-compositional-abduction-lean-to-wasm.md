# Ren: WENLI3 — Compositional Classical-Chinese Abduction (`WenLiAbduce`), Cross-Clause `NoErasure` Discharge & 0-Import WASM (`Op 17`) (9 December 2026)

9 December 2026 (WIB, +07:00). Ren's verbatim Chinese messages from Antigravity session `6cfe5dc9-c5f5-4488-a2a6-c8b963818db1` directing the move from pre-registered predicate-frame lookup to a compositional Classical-Chinese situation abducer implemented first in 0-axiom Lean 4 (`WenLiAbduce`) and mirrored 1:1 into 0-import WASM (`daoli-cgg` Op 17) and the local Browser IDE, kept verbatim with his exact wording and punctuation preserved; AI context separated.

## Verbatim messages from Ren

### Message 1 (`2026-12-09 04:00` WIB)

> 把我们现在所有的文作为一门语言给我介绍一下，让我知道它大概是怎样 worked 的，然后它跟文言文之间的主要差异来自于哪里。

### Message 2 (`2026-12-09 04:08` WIB)

> 文言文：极度依赖读者共享的生活常识与文化默契，主语、条件、对象、范围都可以静默省略，读者靠“心领神会”补齐。例如“抓则稳”，人读起来很自然。 对于我们来讲，最好的方式是，当我们把这一段文或者把一段文言文输入进去的时候，它就可以去把所有需要的、心领神会的东西 represent 出来，就是它自己可以去 infer 这里面需要什么样的变量，有哪些信息消失了。然后这样子的话，大多数的文言文应该都可以 work，只是我们会通过字的组合的过程之中，去找到这个在什么样的 situation 之中可以 work，并且把这个 situation 给输出出来。然后如果我们的字中本身有这些 situation，然后这个 situation 在上下文中展示出来，那我们就知道这段 situation 是存在的，situation 没有消失，所以说它的 information 没有被擦除之类的。你可以理解我的意思吗？

### Message 3 (`2026-12-09 04:13` WIB)

> 完全正确

### Message 4 (`2026-12-09 04:19` WIB)

> 55f3a122-b93a-4df1-bddf-d41ec21b199b 这个 session 已经在研究 native 的重构核心了。对于我们来讲，你之前说的这些我觉得都很对。我们在当下这个 situation 中，我们思考一下，怎样是最好的，能让这个文言文自然落入文的这样的一种表达，然后和这样的一种设计架构。

### Message 5 (`2026-12-09 08:02` WIB)

> 这是 4 小时之前了，你看一下最新的进展现在怎么样了，你所想做的这些东西是不是已经为搞定了？

### Message 6 (`2026-12-09 08:17` WIB)

> 现在的 wenli_kernel.py 是“预登记谓词框 + 规则触发”的标杆引擎，还不是“任意文言文按字组合自动反推主情境”的通用组合引擎 对 wenli_naming_tree.json 里已经登记好 PredicateFrameSpec 的那一类结构（如 抓则稳、必飞 及其 6 个经典变体）和少数几个手写锚点句（道可道、和而不同、天行健），它跑得极其精准； 但如果你随便丢一段未预登记的普通文言文进去（比如“水能载舟，亦能覆舟”、“竭泽而渔，岂不获得，而明年无鱼”、“知止而后有定”），它目前只能跑通用闸门（查有没有 如、S3 规范词、裸 当、FW1），还不能真正靠单字/关系算子组合（则/而/之/不/凡/者/以/所 + 观/使/储/耗/补/合/化/展）去自动合成它的关系骨架、反推出隐含变量与生效情境，再跨句核销哪些信息未擦除。 研究一下为什么有没有 session 正在推进这一部分，然后我们最新的对于这个解释器的设计是在正确的方向了吗？它可以帮我们把这些都补上了吗？

### Message 7 (`2026-12-09 08:23` WIB)

> 你思考一下，我们需要这么多的 Python 吗？所有的东西都是在 Lean 里面写的，我们可以直接拿来直接用吗？或者我们采取 browser 的策略，甚至说把整个 Lean 都可以编译到 browser 里面，然后我们先用 Lean 实现一个。什么是最好的方法？请思考一下，然后帮我分析分析。我觉得你的诊断是对的，然后现在我们需要一个 clear picture。

### Message 8 (`2026-12-09 08:26` WIB)

> /swarm 我觉得很清楚了，你可以开干。但是请保持与其他各个 session 的 situational awareness，不要与其他的工作重叠冲突，并且同时与 coordinator collaborate，确保你可以持续地把你这一部分的东西以你想要的方式去不断地推进下去，同时又让其他的东西一起共同进展。如果你需要等待时机，你可以等待时机，但是我们的目标是完成。

## AI context (not Ren's words)

- AI-written context note (9 December 2026, Row `WENLI3`):
  - Following Ren's diagnosis (`Message 6`) and architectural question (`Message 7`), the swarm implemented the executable compositional Classical-Chinese situation abducer first in 0-axiom `Init`-only Lean 4 (`experiments/integrated-correction/general-framework/generative-basis/lean/wen-li-abduce/`) with machine-checked invariants directly over `abduceText`, and mirrored it 1:1 in 0-import `#![no_std]` Rust/WASM (`daoli_cgg_wasm.wasm` Op 17) and the offline Browser IDE tab **「镜 · 文言反推 (`WenLi Op 17`)」** (`daoli-wasm/web/`).
  - Independent blind Classical-Chinese evaluation (`blind_classical_eval.py`) and red-team findings are documented in `experiments/integrated-correction/general-framework/generative-basis/lean/wen-li-abduce/ADVERSARIAL-REPORT.md`.
