# Bounded `DW` Non-Dualist Relational Wording Audit Note (`FFP1`)

> **Scope & Guardrail:** Read-only bounded scan across the 8 untouched public fronts (`START-HERE{.zh}.md`, `ONE-PAGE{.zh}.md`, `USES{.zh}.md`, `ALIGNMENT-FOUNDATION{.zh}.md`). Following `_process/board/rows/DW.md` and `dw-dualist-wording/NOTE.md`, this scan does **not** run a blind word-ban; it flags specific subject-object, bare-container, and ruler/contest prose metaphors outside code spans/Lean names and proposes theorem-faithful relational rewrites for a future `DW` pass.

## Summary (16 Candidate Lines Across 6 Files)

| File | Candidate Lines |
|---|---:|
| `theories/becoming/topics/START-HERE.zh.md` | 1 |
| `theories/becoming/topics/START-HERE.md` | 2 |
| `theories/becoming/ONE-PAGE.zh.md` | 0 |
| `theories/becoming/ONE-PAGE.md` | 0 |
| `theories/becoming/topics/USES.zh.md` | 7 |
| `theories/becoming/topics/USES.md` | 4 |
| `theories/becoming/ALIGNMENT-FOUNDATION.zh.md` | 1 |
| `theories/becoming/ALIGNMENT-FOUNDATION.md` | 1 |

| Pattern Category | Count |
|---|---:|
| `en_container_beyond_outside` | 2 |
| `en_knower_verb_read_see` | 3 |
| `en_ruler_contest_metaphor` | 2 |
| `zh_container_beyond_outside` | 2 |
| `zh_knower_verb_read_see` | 4 |
| `zh_ruler_contest_metaphor` | 3 |

## Candidate Rewrites (Preserving Exact Theorem Premises & Rule 2)

### `theories/becoming/topics/START-HERE.zh.md` (1 hits)

- **Line 17 (`zh_knower_verb_read_see`, matched `看不见`):**
  - *Current:* `` 1. **优化压低目标看不见的条件。** 在权衡余地（`room`）下，沿可见信号递增的最优解会把每个未耦合条件压到允许范围的最低处（[记录](../results/records/what-an-optimum-does-beyond-what-couples-in.md)）。*止步于：* 权衡是显式前提，定理不替人作价值判断。 ``
  - *Candidate relational rewrite:* 改以关系措辞表述：`不对其造成差别的条件`、`未能耦合进选择的变化`、`相待而不及之处`（保留 Lean 定理名与 `读取之环` 原名）。

### `theories/becoming/topics/START-HERE.md` (2 hits)

- **Line 17 (`en_knower_verb_read_see`, matched `what the goal cannot see`):**
  - *Current:* `` 1. **Optimization drains what the goal cannot see.** Under trade-off (`room`), every optimum rising with coupled inputs pushes every uncoupled condition to its eligible floor ([... ``
  - *Candidate relational rewrite:* Re-say relationally using `couples into` / `makes a difference to` / `histories indistinguishable through its couplings` (e.g., `differences that make no difference to the selection`).
- **Line 18 (`en_ruler_contest_metaphor`, matched `a self-resetting rule can stay locked`):**
  - *Current:* `` 2. **A rule reset only from the share it favours can lock.** Under three noiseless conditions, a self-resetting rule can stay locked as uncoupled losses grow ([record](../result... ``
  - *Candidate relational rewrite:* Re-say via fixed-point / loop closure: `stays invariant under the step`, `has no course satisfying...`, or `excludes`.

### `theories/becoming/ONE-PAGE.zh.md` (0 hits)

- No bounded DW candidate hits flagged outside code spans.

### `theories/becoming/ONE-PAGE.md` (0 hits)

- No bounded DW candidate hits flagged outside code spans.

### `theories/becoming/topics/USES.zh.md` (7 hits)

- **Line 17 (`zh_knower_verb_read_see`, matched `视野之外`):**
  - *Current:* `` 2. **哪些变化能传到决策那里？**（什么会对指标、投票或评分细则造成差别，什么落在它的视野之外？） ``
  - *Candidate relational rewrite:* 改以关系措辞表述：`不对其造成差别的条件`、`未能耦合进选择的变化`、`相待而不及之处`（保留 Lean 定理名与 `读取之环` 原名）。
- **Line 18 (`zh_ruler_contest_metaphor`, matched `规则已经锁定`):**
  - *Current:* `` 3. **这些变化何时还能改变结果？**（是在储备越过不可回返之点之前，还是在规则已经锁定之后？） ``
  - *Candidate relational rewrite:* 改以动力与比较关系直陈：`自重设回路在步进下保持不变`、`由动力学与参数分界所不蕴涵`。
- **Line 24 (`zh_knower_verb_read_see`, matched `读取什么`):**
  - *Current:* `` - **在 AI 评判者与流水线漂移或锁定前先行审计。** 一份具体表单映射评判者读取什么、遗漏什么、优化会在何处耗竭它所不读之物，以及自我指涉更新会在何处锁定。 ``
  - *Candidate relational rewrite:* 改以关系措辞表述：`不对其造成差别的条件`、`未能耦合进选择的变化`、`相待而不及之处`（保留 Lean 定理名与 `读取之环` 原名）。
- **Line 32 (`zh_ruler_contest_metaphor`, matched `绝不由动力学强迫`):**
  - *Current:* `` **你可以停在这里**，直接跳往任一路径。贯穿全图，因果诊断与伦理承诺始终分开。请问三个问题：*什么在维持它？损失能否及时传到决策并使其转向？即使该损失永远不会回来，决策者是否仍将它算在内？* 动力学在模型上回答前两个问题。给定立场（`p : Pos`）、形成（`f : F`）与一条可满足的纯动力学律，没有任何这样的律会对一切意义赋值蕴涵 `Unres... ``
  - *Candidate relational rewrite:* 改以动力与比较关系直陈：`自重设回路在步进下保持不变`、`由动力学与参数分界所不蕴涵`。
- **Line 45 (`zh_knower_verb_read_see`, matched `读不到`):**
  - *Current:* `` **今天能做的。** 映射一项奖励、一个评判者或一次评测读不到什么，以及它的规则可能在何处锁定：[审计一个语言模型评判者](USES-EXAMPLES.zh.md#auditing-a-language-model-judge)与[它的表单](USES-EXAMPLES.zh.md#the-judge-audit-as-a-sheet)。 ``
  - *Candidate relational rewrite:* 改以关系措辞表述：`不对其造成差别的条件`、`未能耦合进选择的变化`、`相待而不及之处`（保留 Lean 定理名与 `读取之环` 原名）。
- **Line 47 (`zh_ruler_contest_metaphor`, matched `规则会永久锁定`):**
  - *Current:* `` - **已证明。** 经由选择者诸耦合无从分辨的两段历史，会被同样地选择（[03](../chapters/03-KNOWING.md#r-selection-through-couplings)）。在有*余地*之处，随耦合进来者而上升之序的每一个最优解，都把未耦合进来的依存耗竭到任何合格结果所耗竭的程度（[05 §7](../chapters/05-... ``
  - *Candidate relational rewrite:* 改以动力与比较关系直陈：`自重设回路在步进下保持不变`、`由动力学与参数分界所不蕴涵`。
- **Line 74 (`zh_container_beyond_outside`, matched `落在上游律因果锥之外`):**
  - *Current:* `` 3. *因果锥不可见性与滞后余裕。* 落在上游律因果锥之外的下游效应，在扰动前缀匹配时让任意状态与扰动类型下的上游状态、动作与可靠监测器保持完全相同（`universal_causal_cone_invariance`；`causalCone_blocks_upstream_monitor` 需要共享 `(L, M, δ, u₀)` 且满足前提的对照运... ``
  - *Candidate relational rewrite:* 改用 `所不及`、`不出……所涉` 或明指 `在所耦合的条件之外`。

### `theories/becoming/topics/USES.md` (4 hits)

- **Line 13 (`en_container_beyond_outside`, matched `lies outside its view`):**
  - *Current:* `` 2. **Which changes can reach the decision?** (What makes a difference to the metric, vote, or rubric, and what lies outside its view?) ``
  - *Candidate relational rewrite:* Name the uncoupled domain explicitly: `conditions not coupled into <selector>` or `where <condition> makes no difference to the step`.
- **Line 14 (`en_ruler_contest_metaphor`, matched `the rule has locked`):**
  - *Current:* `` 3. **When can they still change what happens?** (Before the reserve passes its point of no return, or after the rule has locked?) ``
  - *Candidate relational rewrite:* Re-say via fixed-point / loop closure: `stays invariant under the step`, `has no course satisfying...`, or `excludes`.
- **Line 20 (`en_knower_verb_read_see`, matched `what it misses`):**
  - *Current:* `` - **Auditing AI judges and pipelines before they drift or lock.** A concrete worksheet maps what a judge reads, what it misses, where optimization can drain what lies beyond it,... ``
  - *Candidate relational rewrite:* Re-say relationally using `couples into` / `makes a difference to` / `histories indistinguishable through its couplings` (e.g., `differences that make no difference to the selection`).
- **Line 40 (`en_knower_verb_read_see`, matched `evaluation cannot read`):**
  - *Current:* `` **Do today.** Map what a reward, judge, or evaluation cannot read and where its rule can lock: [the language-model judge audit](USES-EXAMPLES.md#auditing-a-language-model-judge)... ``
  - *Candidate relational rewrite:* Re-say relationally using `couples into` / `makes a difference to` / `histories indistinguishable through its couplings` (e.g., `differences that make no difference to the selection`).

### `theories/becoming/ALIGNMENT-FOUNDATION.zh.md` (1 hits)

- **Line 7 (`zh_container_beyond_outside`, matched `耦合闭包之外`):**
  - *Current:* `` **核心对齐论题。** 这条技术脊柱是**见道（Seeing the Way）**在`用`域（经验接触与对齐护轨器）的落地——把如同素数一样本来就在那里的延续、盲区、暗耗、**自盲吸锁**（旧称*元吸引子*）与组合不变量形式化出来，让人、各学科与 AI 拥有共同可核验的地面（[AGENTS.md](../../AGENTS.md) · [18 项标准术... ``
  - *Candidate relational rewrite:* 改用 `所不及`、`不出……所涉` 或明指 `在所耦合的条件之外`。

### `theories/becoming/ALIGNMENT-FOUNDATION.md` (1 hits)

- **Line 7 (`en_container_beyond_outside`, matched `beyond its coupling`):**
  - *Current:* `` **The core alignment thesis.** This technical spine is the Empirical Contact (`用`, `▷`) and Alignment Guard face of **Seeing the Way (`见道`)**, mapping **道理 / wisdom**—structural... ``
  - *Candidate relational rewrite:* Name the uncoupled domain explicitly: `conditions not coupled into <selector>` or `where <condition> makes no difference to the step`.

