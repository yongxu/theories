# Adversarial Paper Attack (v2, Post-Critique): `Becoming.CausalConeDownstream` & `Becoming.HandoffOptionEntry`

*AI-written (Hard Unknowns Wave 2, 25 November 2026). Pre-Lean mathematical blueprint and falsification specification following independent adversarial critiques from `claude` Opus and `cx` (`gpt-6.2-astra`, session `01a20f80-f1b1-7620-96d2-37a86df5a7ea`). Verified local-only inside worktree `integrator-main` on branch `hard-unknowns-cone-handoff` cut from `main` (`98e0ce989`), `0` overlap with active sibling sessions.*

---

## Scope & Honest Epistemic Boundaries (`AGENTS.md` Rules 1–2)

These two pure-prelude (`Init`-only, `0`-axiom) Lean 4 modules close two genuinely open gaps remaining on `main` (`98e0ce989`):

1. **`Becoming.CausalConeDownstream`** — closes the universal causal-cone downstream impossibility and structural return characterization left open beyond concrete `OrderUpdater` dynamics (`08-METHOD.md` §12 item 12, `DIRECTION.md` line 57, `item12-endogenous-emergence-2026-11-24/NOTE.md` §5.1):
   - Establishes universal noninterference over **all** causal-cone-factored `AdaptiveMech` controllers (arbitrary internal carrier `S`, arbitrary memory, shared open-loop disturbance stream `δ`), agreeing pointwise with `EndogenousEmergence.closedOrbit` at `Dist = Unit`.
   - Proves the exact **open-loop equivalence** (`cone_joint_viable_iff_openLoop`) and upgrades the single-step trap into a **buffered mistake-headroom plant** (`h : Nat`, `d₀ = h + 1`, `GuardD d := 1 ≤ d`): proving both universal flip impossibility at `t = 2h + 1` (defeating alternating hedging as well as pre-loaded initialization) and the **exact delayed-signal latency threshold `L ≤ 2h`** (vs. `L ≤ h` for non-hedging constant probes).
   - Grounds projection `(u, d, s) ↦ (u, s)` directly in `CausalAbstraction.ExactCausalAbs` (+ `Lifts`) and eternal `Viability.Kernel` `OplaxHistory.FiberViabilitySplit` (`fiberSplit_refutes_macro_viability_soundness`), couples `ScopeDynamics.UncoordinatedCommons` to a dependent guard with a **horizon yield-reversal theorem** (short horizon favors overdraw; longer horizon reverses strictly forever), and analyzes three distinct structural operations on the decision problem — hidden role uncertainty, mediated forgiving institutional gate (universally forcing `d` via upstream viability when tolerance ≤ `h`, joining `ScopeDynamics.reciprocal_coupling_stabilizes_scope`), and protected verified witness port (restoring epistemic reach while admitting upstream-indifferent controllers achieving identical or strictly higher upstream return).
   - Pairs directly with `ScopeDynamics.scopeLaw_admits_rival`, `ScopeDynamics.scopeLaw_cannot_entail_unrestricted`, and `Clearing.center_not_derived`, while explicitly preserving Rule 1/2 honesty: no taxonomy completeness over all possible socio-technical architectures is claimed, and **生生 (`Unrestricted`)** stays offered beside the dynamics rather than derived.

2. **`Becoming.HandoffOptionEntry`** — formalizes the remaining unformalized half of `DIRECTION.md` line 26 (`ZETA-AND-THE-FULL-MAP.zh.md` §8.2–§8.3):
   - Defines exact `Nat`-scaled threshold-decision value `optVal` clipped per fine cell, connects directly to `Becoming.HeldForReading` (`total_by_cells`, `leastThrough`, `least_through`, `least_zero_iff`, `finer_least_le`), proves exact per-cell coarsening loss `min(A(z), C(z))`, proves all-threshold invariance `↔` equal conditional cross-products `P₁ * T₂ = P₂ * T₁` (with constructive midpoint threshold `k = P₁ + P₂, D = T₁ + T₂` and zero-mass safety), verifies the `ZETA` §8.3 `(0.6, 0.9) ↦ 0.75` witness (`0` loss at `1/2`, `6/80 = 3/40` at `3/4`), and proves the exact **aligned-grid Brier variance gap identity** `2 * ∑_{k<D} L_k = ∑_o T_o * |n_o - n_{g(o)}|²` (yielding `2 * 90 = 180` and `9/800` at `D = 20`).
   - Models **greedy marginal newcomer screening** explicitly as a corollary of the all-threshold ratio theorem (conditional independence wrt baseline gives `0` gain at every threshold), proves the **XOR complementary-pair separation** (both singletons `0` gain everywhere vs. joint pair `2 * min(k, D - k) > 0` for `0 < k < D`, discrete aligned `D = 2` rate `1/8`, exact `Q`-fixed redundant-copy `(A, A)` `0`-gain control, plus a two-phase deadline operational `Viability.Kernel` separation and join to `EndogenousDetectionRace` Part B).
   - Proves the sharp **arbitrary-decoder handoff bit-loss lower bound `⌊B / M⌋`** (simplified from `⌈(B+1)/M⌉ - 1`) via spaced collisions `enc(i * H)` calling `Prelude.revisits_within`, without monotonicity assumptions on `allow`, in constructive disjunction form (`unsafe witness ∨ loss ≥ ⌊B / M⌋`), proves encoder `OplaxHistory.FiberViabilitySplit` via `fiberSplit_refutes_macro_viability_soundness` for all `0 < M ≤ B`, proves exact tightness (`encOpt r := r / (B/M + 1)`, `allowOpt m q := decide (q ≤ m * L)`), and separates scalar `B = 30` pre-proposal handoff (`4` bits loses `1`; `5` bits loses `0`) from three-way split (`(a+1)(b+1)(c+1) ≤ 1331` by pure-`Nat` AM-GM smoothing vs. `5456` reflected safe triples, plus holder-in-the-loop post-proposal gate timing contrast).

---

## Pre-Registered Falsification & Tamper Gates

| Gate | Requirement | Verification |
|---|---|---|
| **G1 (0-Axiom Purity)** | Every declaration in both modules has empty axiom report (`with_axioms: {}`) on pure `import Init` core closure; `0` `sorry`/`axiom`/`private`/`lemma`/`class`/unnamed `instance`/`funext`/`propext`/`Quot.sound`/`Classical.choice`/`native_decide`/`MARKET_WORDS`. | `scratch_build.py` + AST/regex scan |
| **G2 (No First-Move Confound)** | Blindness impossibility uses the buffered `(h, θ)` plant and proves both universal collapse at `t = 2h + 1` AND the `L ≤ 2h` vs `2h + 1 ≤ L` iff threshold law. | `test_tamper_1_cone_exceed_latency_bound` + Python exhaustive sweep |
| **G3 (Buffered Positive Channels)** | Mediated gate and open witness port actually run and succeed on the positive-headroom buffered plant (`h ≥ 1`) with shared initial probe `a₀ = true`. | `test_tamper_2_cone_drop_buffered_headroom` |
| **G4 (Constructive Handoff & Option Loss)** | `ZETA` §8.3 shifted-threshold loss (`3/40`) and `B = 30` static/4-bit bounds resist tightening; independent `Fraction` checks match every Lean constant. | `test_tamper_4_*`, `test_tamper_5_*`, `test_independent_combinatorial_and_rational_checks` |
| **G5 (Axiom Injection Rejection)** | Any `sorry` inserted in a proof is caught immediately by the axiom audit (`sorryAx` reported). | `test_tamper_3_cone_inject_sorry_caught_by_audit` |

## Empirical Recognition Boundary (`AGENTS.md` Rule 2)

Every theorem establishes deductive necessity within its discrete mathematical structure. Recognizing that an actual AI system, institutional monitor, open-entry port, or multi-party protocol satisfies prefix-shared disturbance invariance, honest buffered detection latency `L ≤ 2h`, conditional invariance wrt a table, or `SafeHandoff` bounds remains an empirical check outside Lean.
