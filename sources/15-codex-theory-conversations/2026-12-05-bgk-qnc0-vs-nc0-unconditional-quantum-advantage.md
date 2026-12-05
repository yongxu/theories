# BGK 2018 Unconditional `QNC^0` vs. `NC^0` Quantum Advantage (`BGK1`)

5 December 2026, ~19:18–19:49 WIB, Antigravity Desktop chat in `/Users/ren/theories` (conversation `c9ebc3f3-2fa1-4220-b93a-8fa2431cd35a`). Ren's Chinese messages are verbatim; AI reading is separated below.

## Verbatim messages from Ren

### Message 1 (19:18 WIB) — Asking about prior $P \neq NP$ progress and whether $P \neq NP$ or $P \neq BQP$ can be proved

> 看一下我们之前探索的p!=np的证明怎么样了，我们能不能证明，或者，证明其他一些非常重要的结论，例如P!=BQP

### Message 2 (19:49 WIB) — Authorizing execution of the BGK 2018 unconditional $QNC^0$ vs. $NC^0$ separation

> 请拿下 最值得先拿下的硬里程碑：BGK 2018（
> 𝑄
> 𝑁
> 𝐶
> 0
> QNC
> 0
>  vs 
> 𝑁
> 𝐶
> 0
> NC
> 0
>  无条件量子优势）——它真正满足了“不用任何预言机、不用任何未证假设，无条件证明量子严格超越经典”，而且和我们 QuantumOperatorLayer 里的非局域性是一脉相承的。

## AI reading (not Ren's words)

- Authorizes board row `BGK1` (`_process/board/rows/BGK1.md`, `order: 176`, isolated APFS CoW worktree `.claude/worktrees/bgk1-quantum-advantage`, branch `antigravity/bgk1-quantum-advantage-20261205`, strictly local per `AGENTS.md` Rule 7 — zero pushes, zero external sends, zero paid runs, zero edits to frozen kernel files; strictly disjoint from `HC-TRAIN-28` and all concurrent sessions).
- **Lean 4 package `QuantumShallowAdvantage`** (`experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/`), building strictly downward atop `Becoming.Kernel.{Modal,FiniteCounting}`, `Becoming.FinitePrefixFirewall`, `ProjectionAudit.Core`, `OperationalSpace.Base`, `QuantumOperatorLayer`, and `QuantumMultiBody`, with zero `UniversalKernel` imports:
  1. `ClassicalLightCone.lean` (`0`-axiom `[]`, `Init` + `Becoming.Kernel.{Modal,FiniteCounting}` + `ProjectionAudit.Core` only, zero Mathlib): 3-player Mermin–GHZ nonlocal game (`≤ 3/4`), concrete layered classical circuit with bounded fan-in `K` and unbounded fan-out, explicit 2D grid routing (`ValidGridSpec`, disjoint 3-path construction, `BGKRelation`), and exact double-counting light-cone isolation bound (`≤ 3 * |specs| + 27 * K^d * L^6`).
  2. `GHZQuantumPrimitives.lean`: concrete Clifford gates, 3-qubit GHZ state + Pauli-framed Born win-probability `1`, exact 4-qubit Bell swapping (`1/4` per outcome, XOR Pauli frame), exact 6-qubit hub GHZ fusion (`1/8` per outcome), and arbitrary-length inductive path swapping.
  3. `QNC0GridProtocol.lean`: depth-5 2D-local grid quantum circuit `bgkGridCircuit` with pairwise disjoint gate supports and exact winning probability `1` for every `L ≥ 4` and valid GHZ promise instance.
  4. `RandomizedSeparation.lean`: randomized classical circuits `avgClassicalWinProb ≤ 3/4 + O(K^d / L)`, unconditional separation theorem `QNC^0` vs `NC^0`, and `Ω(log L)` classical depth lower bound.
  5. `QuantumShallowAdvantage.lean` + `HeadlineContracts.lean`: Firewall 1 (finite grid prefix blindness), Firewall 2 (evaluative independence), and explicit `ParamIndep` boundary (`QNC^0 ≠ NC^0 ⇏ P ≠ BQP`).
- Companion `-O`-safe verifier, live tamper suite, pure-stdlib simulation lab (`experiments/quantum-shallow-advantage-lab/`), and bilingual guides strictly under `theories/becoming/topics/QUANTUM-SHALLOW-ADVANTAGE{.zh}.md` (`SH1` Layout Rule 1).
