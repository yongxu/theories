# The Second Arrow of Time: NP-Hardness Physical Postulate, Causal Asymmetry, Compositional Scaffolding & Firewalls (`CB2`)

3 December 2026, ~23:15–23:37 WIB, Antigravity Desktop chat in `/Users/ren/theories` (conversation `5534ae15-abe0-4c47-8389-3437af565ec3`). Ren's Chinese messages are verbatim; AI reading is separated below.

## Verbatim messages from Ren

### Message 1 (~23:15 WIB) — Asking whether `P = NP` would break causality, entropy/loss, and compositional structure

> 我刚刚又思考了一下 P 不等于 NP 的这个问题的证明。你看，如果从我们的这套核心的道理出发的话，首先它是因果的。然后这种因果它是不断的通过关系传递变化的。然后在这个过程中，有一些东西还会丢失，它还会产生熵。然后它整体上来讲，它的整体的这个信息的走向，它不应该可以一直保持一个爆炸式的增长。然后对于任何的定理来讲，它首先自身就是一个结构。然后当结构与结构出现的时候，才有新的基于它们为结构和结构产生的 composition，或者说在这个过程中看到了某一些一致性的接口或者 whatever you call it。然后是在这样的一些条件之下，变化和因果才成立。如果 P 等于 NP 的话，那因果会成立吗？你可不可以从这个角度去思考一下？

### Message 2 (~23:29 WIB) — Pushing back on open structural novelty vs. static compression, and directing continuation on the Physical / Worldview Postulate layer

> 关键在这里：多项式算法根本不需要让信息“指数爆炸增长”去遍历 
> 2
> 𝑛
> 2
> n
>  个分支。 它靠的是结构压缩——在每一步只处理多项式比特，却把指数级搜索空间折叠掉了。所以，“因果流不能在多项式步里制造指数级信息”本身是对的（时间层次定理 P ⊊ EXP 某种意义上就在说这个），但它拦不住“用结构压缩绕开枚举”。
>
>
> 如果我们没有办法去产生新的结构，而只是对已有的结构进行压缩，或许可以。但是，如果我们制造新的结构需要建立在之前在它的那个 situation 中有那些结构可以去产生这个新的结构的可能性，而这个新的结构它又产生了新的结构的可能性的增长和变化，因为它是一个变化的过程，是不可能就是 P 等于 NP 的。 
>
>
> 你之后的回答都非常认同，请继续：物理 / 世界观公设层（对应 Rule 2 经验边界，像热力学第二定律或光速不变）：

### Message 3 (~23:37 WIB) — Authorizing full completion of the Second Arrow of Time (`NP`-Hardness Physical Postulate) connecting `CausalFlowPhysics`, `InevitableLaws`, and `ComplexityBarriers`

> 是的，完全没错。我们可以把这个圆满地做完，那是我想要的。你可以开一些 sub-agents，你也可以多去思考一下，但是这个非常非常地重要。

## AI reading (not Ren's words)

- Authorizes board row `CB2` (`_process/board/rows/CB2.md`, `order: 140`, isolated APFS CoW worktree `.claude/worktrees/cb2-computational-arrow`, branch `antigravity/cb2-computational-arrow-20261203`, strictly local per `AGENTS.md` Rule 7 — zero pushes, zero external sends, zero paid runs, zero edits to frozen kernel files, `lakefile.toml`, `periphery-manifest.json`, `lean-architecture.json`, `FOUNDATION-FREEZE-v1.json`, or `papers/CATALOG.json`, zero `UniversalKernel` imports, strictly disjoint from `CB1`, `CFP2`, `CFP3`, `SA1`, `EA2`, `EA3`, `ES1`, `PRC*`, and `LR*`).
- **Stratum 1 Lean 4 package `ComputationalArrow` (`experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow/`, building strictly downward atop landed `Becoming.Kernel.{Modal,Diagonal,FiniteCounting,Enriched,DissipativeOpen}`, `Becoming.FinitePrefixFirewall`, `Becoming.DescriptionComplexity`, `OperationalSpace.{Base,Models.QuantumL3}`, `CausalFlowPhysics.InternalEntropyProduction`, and `ProjectionAudit.{Core,SeamAndTurn}`):**
  1. `CausalAsymmetry.lean` (`L1`, strictly `0`-axiom `[]`, `Init`-only): explicit bit-vector witness search-to-decision self-reduction, collapse of worst-case and finite-uniform average-case one-way causal asymmetry (`P = NP ⇒ ¬ ∃ OWF`), time-bounded causal-seed complexity $K^t$ counting incompressibility and collapse of $K^t$ seed inversion via `Becoming.DescriptionComplexity`, and the contrast theorem proving that open-ended diagonal novelty (`Becoming.Kernel.Diagonal.Unfolds`) survives even under static bounded-witness collapse.
  2. `CompositionalScaffolding.lean` (`L1`, strictly `0`-axiom `[]`, `Init`-only): folding-funnel polynomial reachability via `Becoming.Kernel.Enriched` bounded-rank stabilization, additive modular scaffold complexity vs. multiplicative flat search separation, needle-in-a-haystack adaptive query lower bound via `Becoming.Kernel.FiniteCounting`, honest white-box algebraic shortcut wall (showing local landscape trapping alone does not imply global computational hardness), and construction-time modular pass-through linear verification vs. lossless post-hoc opaque point-trojan query wall joined directly to `ProjectionAudit.{Core,SeamAndTurn}`.
  3. `CausalLoopAndNonlinearCollapse.lean` (`L2/L3`, standard 3 axioms, joining `OperationalSpace.Models.QuantumL3`): linear CPTP non-amplification of exponentially small $2^{-n}$ SAT signals via `OperationalSpace` base-norm DPI; Deutschian closed timelike curve (CTC) fixed-point CPTP Kraus channel solving arbitrary SAT verification with probability 1 on a single verifier call (`sat` support strictly inside witnesses; `unsat` unique uniform fixed point); physical post-selection (`PostBQP`) constant-gap amplification in one verifier call; and smooth Abrams–Lloyd-style nonlinear state amplification $g(p) = 2p/(1+p)$ amplifying $2^{-n}$ to $\ge 2/3$ in $n+1$ steps (violating base-norm DPI).
  4. `TwoArrowsOfTime.lean` (`L2/L3`, standard 3 axioms, joining `CausalFlowPhysics.InternalEntropyProduction`): exact independence of the thermodynamic arrow of time ($\Sigma \ge 0$ via Reeb–Wolf / `CausalFlowPhysics`) and the computational arrow of time (zero-entropy closed unitary permutation circuits exceeding any sub-factorial gate budget via Shannon gate-ball counting, contrasted against 1-gate positive entropy production `cz_einselection_entropy_and_classicality`, plus key-blind unitary scrambling marginal vs. global reversibility).
  5. `ComputationalArrow.lean` (root): explicit non-axiomatic `NPHardnessPostulate` empirical-physical premise interface, conditional physical-law filter theorems (ruling out poly-resource Deutsch CTCs, nonlinear amplification, and exact post-selection under the postulate), Firewall 1 (`Becoming.FinitePrefixFirewall`: finite benchmark prefixes never certify eternal `NPHardnessPostulate` or joint two-arrow premises), and Firewall 2 (`OperationalSpace.metaethical_firewall_universal` & `ParamIndep.cannot_entail`: two arrows of time never entail Stratum-3 `生生`).
  6. `HeadlineContracts.lean`, `-O`-safe `check_computational_arrow.py`, `test_computational_arrow_tampers.py`, and SHA-256 receipt `computational-arrow-verification.json`.
- **Stratum 2 Pre-Registered Empirical Stress Lab (`experiments/computational-arrow-lab/`):** `FREEZE-SPEC.json`, pre-registered held-out runs testing (a) structured folding-funnel / 2-SAT / XOR-SAT vs. random 3-SAT local-search freezing, (b) zero-entropy reversible Feistel scrambling vs. modular pass-through probes, and (c) lossless post-hoc opaque trojan audit wall vs. construction-time interface audit, with explicit failure walls, `tools/daoli.py` lock `NEVER_CERTIFIED_BY_FINITE_LOGS`, and `-O`-safe `unittest` verification.
- **Bilingual Full-Picture Guide (`theories/becoming/COMPUTATIONAL-ARROW{.zh}.md`):** connecting `CausalFlowPhysics` (First Arrow), `InevitableLaws` (Operational/Quantum/Horizon Limits), `ComplexityBarriers` (`CB1` mathematical walls), and `ComputationalArrow` (`CB2` Second Arrow / NP-Hardness Physical Postulate & Alignment Pass-Through), followed by independent cross-model read-only blind adversarial review before freezing for `HC1` merge train.
