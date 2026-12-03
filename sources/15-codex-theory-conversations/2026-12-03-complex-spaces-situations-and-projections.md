# Why Complex Numbers Exist, Space Hierarchy, Situational Discrimination, and Unified Projections (`CFP2`)

3 December 2026, ~20:45–21:01 WIB, Antigravity Desktop chat in `/Users/ren/theories` (conversation `381a5b8a-4e39-488e-8eae-242f12fd7af2`). Ren's Chinese messages are verbatim; AI reading is separated below.

## Verbatim messages from Ren

### Message 1 (~20:45 WIB) — Asking why complex numbers exist, how Hilbert/wavefunction/causal spaces relate, which situations decide between them, and where projections arise

> 为什么复数存在？
> 希尔伯特空间，波函数空间，因果空间，它们之间的关系是什么？需要什么situation来判定？哪里会产生projection？

### Message 2 (~20:54 WIB) — Authorizing deep Lean 4 formalization co-evolving with a panoramic paper, executed in parallel with Astra, after reviewing the execution plan

> 我觉得我们应该把这部分完全深入，然后用 Lean 做形式化，同时生成一个整体的全景图的 paper。这两个是相辅相成、互相进步、互相完整的一个过程。执行可以用 Astra。你可以多平行化，但是请保持方向，或者说在你开始之前，请告诉我你要怎么做。

### Message 3 (~21:01 WIB) — Selecting Western academic physics style in English (with parenthetical Chinese glosses for repository symbols) and full Lean 4 formalization with parallel Astra subagents

> 这篇文章用英文物理学术的方式写吧。里面的符号可以把中文也带上，但是要加个括号之类的。整体西方的学者需要可以理解我们在说什么，并且会认可。然后所有需要 Lean 证明，并且可以完整证明的，让我们都证明出来。我们可以多开几个 Astra 的 sub-agents，然后平行快速地来推进这个。

## AI reading (not Ren's words)

- Authorizes board row `CFP2` (`_process/board/rows/CFP2.md`, `order: 136`, isolated APFS CoW worktree `.claude/worktrees/cfp2-complex-spaces-projection`, branch `antigravity/cfp2-complex-spaces-projection-20261203`, strictly local per `AGENTS.md` Rule 7 — zero pushes, zero external sends, zero paid runs, zero edits to frozen kernel files or `UniversalKernel` imports).
- **Lean-first `CausalSpaceProjection` package (building strictly downward atop landed `Becoming.Kernel.*`, `OperationalSpace.*`, `FrontierB.PostQuantumUniversality`, `CausalFlowPhysics.*`, and `ProjectionAudit.*` without duplication per Board Rule 9):**
  1. `ComplexNecessity.lean`: finite-dimensional $SO(2)$ skew-symmetric generator vs. complex Hermitian/skew-Hermitian $i$-duality; `RealQuantumL3` (`SymMat (Fin d)`) as an `OperationalSpace.BaseNormSpace` with exact realification embedding $\mathbb{C}^d \hookrightarrow \mathbb{R}^{2d}$ reproducing all single-system statistics AND single-source Bell–CHSH $= 2\sqrt{2}$; exact $\mathbb{R}/\mathbb{C}/\mathbb{H}$ composite state-space dimension uniqueness under multiplicative local tomography ($K(d_A d_B) = K(d_A)K(d_B)$ holds uniquely for $\mathbb{C}$ among the three for $d_A, d_B \ge 2$); explicit real bipartite local-tomography blind pair $\rho_\pm = \frac{1}{4}(I \pm \sigma_y \otimes \sigma_y) \in \operatorname{Sym}_4(\mathbb{R})$ indistinguishable by all real product observables $A \otimes B$ yet separated globally.
  2. `RenouNetwork.lean`: Renou et al. (2021) dual-independent-source entanglement-swapping network — explicit 4-qubit complex witness achieving $\mathcal{T}_{\mathbb{C}} = 6\sqrt{2}$, paired with the complete finite-dimensional algebraic impossibility proof that no independent-source real quantum model ($\rho_{AB_1} \otimes \rho_{B_2 C}$ with real symmetric measurements) attains $6\sqrt{2}$ (plus tighter algebraic bound if cleanly certifiable without `native_decide`, stating any numeric NPA ceiling boundary honestly).
  3. `SpaceHierarchy.lean`: `CausalDiscard` (Causality Axiom) on `OperationalSpace.BipartiteComposite` $\implies$ universal No-Signaling; finite-dimensional complex quantum purification & essential uniqueness up to environment unitary vs. `ClassicalL2` anti-purification wall; Hilbert space $\leftrightarrow$ wavefunction space lossless orthonormal-basis coordinate isometry (position vs. Hadamard/DFT momentum), basis symmetry in isolation, and coupling-induced pointer-basis selection via `CausalFlowPhysics.DecoherenceAndClassicality`.
  4. `ProjectionTaxonomy.lean`: unified 5-stage projection chain with exact kernel/loss accounting and strict stage separations — (1) lossless basis representation, (2) partial-trace subsystem projection $\operatorname{Tr}_E$ (joined to Reeb–Wolf $\Sigma = I(S':E') + D(\rho'_E\|\omega_E)$), (3) orthogonal-record idempotent pinching $\mathcal{P}$ vs. biased-bath non-idempotent wall, (4) Lüders conditioning projection strictly separated from Stage 3 decoherence mixture (`traceDist = 1/2 > 0`, rank/entropy jump) + non-commuting readout disturbance + Measurement-Interpretation Firewall (`ParamIndep` / `not_entails`), and (5) macroscopic coarse-graining (`CurieWeissSSB`) $\to$ model/verbal projections (`ProjectionAudit.TwoProjections`) + Firewalls 1 & 2.
  5. `SituationalDiscrimination.lean` + root `CausalSpaceProjection.lean`: structural fiber-split bridge atop `Becoming.Kernel.Modal` & `ProjectionAudit.Core` proving all 6 operational discriminating situations (passive prefix vs. causal intervention; classical `L2` vs. quantum `L3`; real $\mathbb{R}$ vs. complex $\mathbb{C}$; quantum `L3` vs. post-quantum PR-box via `FrontierB`; pure wavefunction vs. mixed subsystem; isolated basis symmetry vs. pointer-coupled basis) plus genuine Firewalls 1 & 2.
  6. `-O`-safe `check_causal_space_projection.py`, `test_causal_space_projection_tampers.py`, `HeadlineContracts.lean`, and SHA-256 receipt `causal-space-projection-verification.json`.
- **English Academic Physics Panorama Paper (Paper 10, co-evolving bidirectionally with Lean):**
  - `papers/complex-spaces-situations-and-projections/paper10-complex-spaces-situations-and-projections.md` written in rigorous Western theoretical/foundational physics style, keeping repository/Chinese terms parenthetically glossed (e.g., `relational step («际»)`, `situationality (情境性)`), backed by machine-checked `citations.json`, `verify_citations.py`, `papers/CATALOG.json` & `papers/README.md` registration (`papers/verify_collection.py --gate` PASS), and concise bilingual guide `theories/becoming/CAUSAL-SPACES-AND-PROJECTIONS{.zh}.md`.
- **Execution & Audit:** Multiple parallel Codex `gpt-6.2-astra` workers across disjoint modules (with serialized/capped `lake build` to respect Mac RAM/swap), followed by dual-family independent read-only blind adversarial review (Codex `gpt-6.2-astra` + Claude `opus` or independent cold reader) before freezing for `HC1` merge train.
