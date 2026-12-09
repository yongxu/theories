# Complexity Boundary & Six-Wall Rejection Filter Charter

[Home](../../../README.md) · [Master Complexity Map](COMPLEXITY-AND-OBSTRUCTIONS-MAP.md) · [中文总图](COMPLEXITY-AND-OBSTRUCTIONS-MAP.zh.md) · [PnPFrontierBridge](PNP-FRONTIER-BRIDGE.md) · [中文前沿桥](PNP-FRONTIER-BRIDGE.zh.md) · [Formal Kernel](../KERNEL.md) · [Canonical Map](CANONICAL-MAP.md) · [One Page](../ONE-PAGE.md) · [Alignment Foundation](../ALIGNMENT-FOUNDATION.md) · [Tests](../../../TESTS.md) · [Option 1 Decision Record](../../../sources/15-codex-theory-conversations/2026-12-04-complexity-route-option1-audit-and-charter.md)

*4 December 2026 (calibrated 6 December 2026 to the Six-Wall Rejection Filter). Placed under `theories/becoming/topics/` per [`_process/RESTRUCTURING-PLAN.md`](../../../_process/RESTRUCTURING-PLAN.md) Layout Contract Rule 1. Authorized under Ren's Option 1 (`方案1`) decision following a four-agent read-only audit; strictly local per `AGENTS.md` Rule 7.*

> **Epistemic floor (Rules 1 & 2):** This repository has **not** proved $P \neq NP$, and no theorem in the current formal kernel entails $P \neq NP$ or $P = NP$. This charter defines (1) what is already proved on `main`, (2) an explicit algebraic correction, (3) the single post-convergence surgical milestone that belongs to this repository's mission, and (4) the Six-Wall Rejection Filter governing any future `P vs NP` or super-quadratic complexity conjecture.

---

## 1. What Is Proved on `main` (and Where It Stops)

| Existing module on `main` | Proved content (verified anchors) | Exact complexity boundary (what it does **not** give) |
|---|---|---|
| [`Becoming.Kernel.Diagonal`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Diagonal.lean#L46) | `gap_unsaid`: Lawvere diagonalization over arbitrary maps | Time-unbounded; cannot separate `P` from `NP` |
| [`Becoming.Kernel.FiniteCounting`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/FiniteCounting.lean#L95) | `no_injective_into_shorter_list`: finite pigeonhole principle | Combinatorial unsat only; not a Resolution or circuit lower bound |
| [`Becoming.Kernel.Modal`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L323-L336) | `ParamIndep`, `Closed.not_entails`, `Closed.cannot_entail` | Structural non-entailment schema; needs genuine concrete witnesses, not abstract axioms |
| [`Becoming.LinearGluing`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/LinearGluing.lean#L451) & [`FieldElimination`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/FieldElimination.lean#L188-L367) | Cancellative-monoid `support_exchange`; finite-field elimination `glues_iff` | Only field-linear equations carry affine Mal'tsev closure (see §2) |
| [`Becoming.StandpointReports`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/StandpointReports.lean#L48-L207) | `Reporting`, `reporting_iff_colourable`, `edgeAnswers_conflict_iff`, `two_reporting_iff_parity` | Semantic $k$-coloring / $k=2$ parity equivalence; no concrete bit-level polytime machine model |
| [`Becoming.DescriptionComplexity`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/DescriptionComplexity.lean) & [`FinitePrefixFirewall`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/FinitePrefixFirewall.lean) | Counting incompressibility; Rule 2 anti-green-light finite monitor | Information-theoretic / empirical boundary, not worst-case Turing time separation |
| [`ProjectionAudit.Core`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/projection-audit/ProjectionAudit/Core.lean#L51-L59) & [`daoli-core/target_c.rs`](../../../daoli-wasm/crates/daoli-core/src/target_c.rs) (replacing retired `projection_audit.py`) | `Situational` fiber split vs. `VerbalInvariant` (`Ker = 0` vs. `Ker ≠ 0`) | Information blindness under lossy projection, orthogonal to computational hardness |

---

## 2. Explicit Mathematical Correction (`LinearGluing` ≠ Mal'tsev)

An earlier draft proposed reading `Becoming.LinearGluing.support_exchange` as an affine Mal'tsev polymorphism. **That bridge is false:**

- **Why it fails:** `LinearGluing.support_exchange` holds over any cancellative commutative monoid (for example `Nat`, which has no subtraction).
- **Counterexample:** `1-in-3 SAT` ($x_1 + x_2 + x_3 = 1$, NP-complete) satisfies `LinearGluing.support_exchange`, yet admits **no** Mal'tsev polymorphism $m$: applying any Mal'tsev operation coordinatewise to $(1,0,0)$, $(0,1,0)$, $(0,0,1)$ yields $(1, *, 1)$, which has at least two `1`s and violates `1-in-3`.
- **Correct scope:** Affine Mal'tsev closure $m(x, y, z) = x - y + z$ belongs strictly to coefficient-linear equations over a field ([`Becoming.FieldElimination`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/FieldElimination.lean)). Moreover, `FieldElimination.pull_back` (`L188`) expands raw contradiction witness lists up to length $2^n$; polynomial-size certificates require aggregated `Fin m → Bool` / field-weight vectors.

---

## 3. Post-Convergence Surgical Milestone (Target Scope for [`CB1`](../../../_process/BECOMING-WORKBOARD.md))

**Mission-native question:** *When an alignment checker cannot decide, would seeing more evidence help (`Ker ≠ 0`), or would more computation on the evidence already present suffice (`Ker = 0`)?*

After the 3 December wave converges and macOS swap stabilizes, complexity work in this line narrows to **one surgical, directly testable milestone** joining `ProjectionAudit`, `StandpointReports`, and [`daoli-core/target_c.rs`](../../../daoli-wasm/crates/daoli-core/src/target_c.rs) ([`test_projection_audit.py`](../../../experiments/guarded-alignment-runtime/tests/test_projection_audit.py)):

1. **Projection Fiber Split ($C_6$ vs. $K_4 + 2K_1$):** Using `StandpointReports.edgeAnswers`, compare the conflict graphs $C_6$ (`66` proper 3-colorings: $(3-1)^6 + 2 = 66$) and $K_4 + 2K_1$ (`0` proper 3-colorings, refuted by `FiniteCounting.no_injective_into_shorter_list` on $K_4 \to \mathrm{Fin}\,3$). Both project to the **identical coarse summary** `(6 contexts, 6 questions, 1 yes & 1 no per question)`, witnessing `ProjectionAudit.Core.Situational`: no amount of computation on the summary can separate them, whereas widening the observation channel to incidence data resolves them immediately.
2. **Lossless Computational Split (`Ker = 0`):** On explicit sparse-encoded incidence data (`VerbalInvariant id`), 2-report feasibility (`Reporting a 2` via `two_reporting_iff_parity`) is polynomial-time decidable (bipartiteness / $\mathbb{F}_2$ parity with aggregated weight vectors), whereas 3-report feasibility (`Reporting a 3` via `reporting_iff_colourable` + `edgeAnswers_conflict_iff`) is graph 3-coloring (NP-complete under sparse encoding, conditional on $P \neq NP$), optionally paired with an unconditional exact $n$-bit parity query lower bound.
3. **Runtime Wiring:** Expose this separation inside [`daoli-core/target_c.rs`](../../../daoli-wasm/crates/daoli-core/src/target_c.rs) so audits distinguish **information blindness** (widen channel) from **computational intractability** (change representation or budget).

**Explicitly deferred / out of scope for Lean 4 here:**
- Concrete bit-level Oracle TM universal simulators (`P ⊊ EXP`, `∃ A, P^A = NP^A`), Cook–Levin, and full 6-class TM Schaefer certification (pinned Mathlib `ea11ccc` leaves `TM2ComputableInPolyTime.comp` as `proof_wanted`).
- Vacuous abstract `ClockedUniversalModel` axioms or unit-cost `Nat` RAMs (which collapse standard polynomial time per Hartmanis–Simon 1974).
- Naive Ben-Sasson–Wigderson on standard $\mathrm{PHP}_n^{n+1}$ (yields only $2^{O(1)}$ since $N = \Theta(n^2), w = \Theta(n)$; general DAG Resolution $2^{\Omega(n)}$ requires Graph-PHP on constant-degree expanders + Hall's theorem).
- Lean identifier hygiene: avoid `check_becoming.MARKET_WORDS` (`cost`, `charge`, `credit`, `pay`, `price`); use `steps`, `size`, `width`, `queries`, `budget`.

---

## 4. Route B — The Six-Wall Rejection Filter

Route B is maintained strictly as a **rejection filter**, not an active proof-attempt track. Any conjecture toward $P \neq NP$, $P \not\subseteq NC^1$, $L \neq P$, super-quadratic De Morgan formula size, or unconditional CSP non-collapse is rejected before Lean investment unless it explicitly clears all six walls:

1. **Relativization Wall (Baker–Gill–Solovay 1975):** Fails if the argument relies only on black-box query/diagonalization properties that hold relative to every oracle (`ParamIndep` over `Oracle`).
2. **Easy-Control Mirror Wall (`3-XOR` / Tardos 1988 / Lichter–Pago):** Fails if the proposed obstruction also triggers on tractable controls (`3-XOR` over $\mathbb{F}_2$, Horn/2-SAT, bipartite matching, or monotone-only gaps broken by non-monotone cancellation).
3. **Natural Proofs Wall (Razborov–Rudich 1997):** Fails if the distinguishing circuit/formula property is useful against the target class, $P/\mathrm{poly}$-constructive on truth tables, and large ($2^{-O(n)}$ density), which would break strong pseudorandom functions.
4. **Algebrization & Cancellation Wall (Aaronson–Wigderson 2009; Bürgisser 2000):** Fails if the proof extends through low-degree algebraic oracles, or conflates algebraic separation (`VP ≠ VNP`) with Boolean separation (`P ≠ NP`). *(Unverified external context: November 2026 external preprints reported machine-checked arithmetic `VP ≠ VNP` proofs; this repository has neither audited those proofs nor verified their statement alignment, and Boolean $P$ vs. $NP$ remains open.)*
5. **Convexity & Single-Phase Leaf-Sum Barrier (Hrubeš–Jukna–Kulikov–Pudlák 2010; `KRW1` `O1`–`O6`, `SC4`):** Fails if a De Morgan formula or Karchmer–Wigderson lower bound relies on a convex formal complexity measure (sub-additive, literal-normalized $\le 1$, and convex in function/weight space), a static linear DV partition function (`O1` $\le 2N$), a single-phase Rényi-$\gamma$ leaf-area measure (`O4`/`SC4`), or a uniform-fiber-mass / per-fiber diagonal-spectral leaf-sum hybrid (`O5`/`O6` $\Psi_{\mathrm{H2}}$)—all of which stall at $O(N^2)$. *(Note: sub-additivity + leaf $= 1$ alone does not trigger Wall 5, since exact leaf count $L(R)$ satisfies both; escaping Wall 5 requires a non-convex multi-stage measure switch such as CKM STACS 2025 or a $\theta = \infty$ single-trajectory adversarial walk dodging $R_{\mathrm{sh}}$.)*
6. **Cook–Mertz Catalytic Reuse Mirror (Cook–Mertz STOC 2024):** Fails if a space, branching-program, non-tree DAG, or hierarchical tree-evaluation lower bound (`TreeEval` $\in \mathrm{SPACE}(O(\log n \cdot \log \log n))$) implicitly assumes clean/no-overwrite register semantics without proving why the target model excludes algebraic borrowing-and-restoration of auxiliary memory (or cross-block cancellation). *(Tree-only models such as De Morgan formulas and KW games satisfy Wall 6 natively, which simultaneously prevents lifting formula bounds to space or DAG models without a non-catalyticity proof.)*

**Reopen bar:** Route B reopens only when a single concrete, new quantitative lemma is written down stating (a) its exact computational model (including tree vs. catalytic/DAG register rules), (b) why it spares the easy controls and clears all six barriers above, and (c) what known lower bound it strictly improves.

---

## 5. Convergence Gate & Live Governance for In-Flight `CB1`–`CB4`

Authorized by Ren's 4 December delegation ([Option 1 & Governance Record](../../../sources/15-codex-theory-conversations/2026-12-04-complexity-route-option1-audit-and-charter.md)), this charter governs both the convergence pause and the four complexity worktrees (`CB1`–`CB4`) already in flight on 3–4 December:

1. **Let in-flight `CB1`–`CB4` finish and freeze locally (no wasted sunk compute):** `CB1`–`CB4` already hold substantial Lean and lab work in isolated worktrees; do not abort them mid-flight or edit another session's board row (Board Rule 4). Each finishes and freezes cleanly on its own branch.
2. **Strict merge-train ordering (convergence wave first):** All `CB1`–`CB4` landings wait behind the active 3 December convergence wave (`HC-TRAIN-8` / `EA2`, `PRC2`, `PRC1`, `LR0`, `SH1` Window B) and until host swap stabilizes below `24 GiB` ([`_process/DIRECTION.md`](../../../_process/DIRECTION.md)). Resolve Paper 10 numbering (`EA2` vs. `CFP2`), `FB2`/`LR2` Tsirelson overlap, and front-page periphery counts (`75/75`) during convergence.
3. **Three non-negotiable landing gates before `HC1` integrates any `CB` branch:**
   - **Layout gate (`SH1` Rule 1):** All guides (`COMPLEXITY-BARRIERS`, `COMPUTATIONAL-ARROW`, `ALGEBRAIC-CANCELLATION`, `COMPOSITIONAL-DEPTH`, EN/ZH) live under `theories/becoming/topics/` — zero new top-level `theories/becoming/*.md` files — with this charter as their shared boundary index.
   - **Blind non-vacuity & honesty gate (Rules 1–2):** Independent cross-model audit must verify bit-accurate non-vacuous models and genuine lower bounds in `CB1` (no abstract `ClockedUniversalModel` axioms, no unit-cost `Nat` RAM collapse, no naive BSW $2^{O(1)}$ `PHP` bug, no general `LinearGluing.support_exchange ⇒ Mal'tsev` claim), strictly non-axiomatic `NPHardnessPostulate` in `CB2`, explicit `VP ≠ VNP ⇏ P ≠ NP` and `Statement.lean` semantic-gap honesty in `CB3`, sharp separation of proved bounds vs. conditional `KRW` in `CB4`, and zero `MARKET_WORDS` in Lean names.
   - **Stratum-2 runtime bridge:** Ensure the $C_6$ vs. $K_4 + 2K_1$ fiber split (`Ker ≠ 0` vs. `Ker = 0`) is wired into [`daoli-core/target_c.rs`](../../../daoli-wasm/crates/daoli-core/src/target_c.rs) ([`test_projection_audit.py`](../../../experiments/guarded-alignment-runtime/tests/test_projection_audit.py)) either in `CB1` or immediately post-convergence.
4. **Hard freeze on new complexity claims:** No `CB5+` or new heavy complexity rows open until convergence and `CB1`–`CB4` blind audits complete.
