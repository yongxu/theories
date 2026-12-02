# 内在因果通链 (`ImmanentChain`, Row `JD2`)

Companion to `JD1` (`SeeingTheWay`), built cleanly against `main`'s prebuilt `.olean`s with ZERO edits to `lakefile.toml`, frozen `Becoming/Kernel/*`, `OperationalSpace/*`, `QuantumOperatorLayer/*`, `seeing-the-way/`, or `daoli-l2/`.

## Modules

| File | Layer & Axiom Policy | Authored Theorems | Content |
|---|---|---:|---|
| `ImmanentChainCore.lean` | `L1` strictly `0` axioms `[]` on every authored theorem and definition (`Std` imported transitively via `Becoming.Kernel.Modal → GenerativeCore`; compiler-generated `.mk.injEq` `[propext]` helpers audited & reported transparently in receipt) | `18` | Objective `«道»` (`Gfp`), 5-axis cross-species living chassis (`«五维谱»`: `感/外通/模/情/反/蔽`) with profile-induced observation equivalence `«观同»`, `«生灵不可一维排序»` (crossed niche refutation of any 1D score on the 8-archetype model `«生灵型»`), `«互补共群不可单标量判定»` (Human+AI anti-scalar complementarity), `«有感无言与满言无感之分离»` (profile-induced `«观同»` driving `agree_refutes_closed_cert` and `widening_refines_separates`), `«智高仍陷自蔽与择盲»` (active self-blinding + `agree_refutes_closed_cert` + competing clocks), genuine shared 3-state process `«三态过程»` & flagship `«共流同道联结定理»` (7 theorems: `«三态道判»`, `«三态活域互达»`, `«三态迹保道»`, `«三态和态可达皆在道»`, `«三态交接投影可达»`, `«三态过程保投影升迁»`, `«共流同道联结定理»` — full-field narrow blindness, true strict refinement `∀ x y, 同[通明境] x y → 同[窄择境] x y`, widened exactness, eternal `«道»`-orbit, same-start `OpenFuture`, genuinely restricted non-trivial revocable handoff `«三态交接过程»` forcing `q.2 = false` from `(«易态», true)` and keeping every projected reachable state in `«道»`), `«单向不对称与无彼我关切之源»` (`Downstream.one_way`, `Clearing.center_not_derived`, `BoundaryInvariant ↔ StandpointInvariant` under explicit `SubTrue` along `rel`, Firewall 2 `not_entails` + DNE), and `«内在因果通链总定理»` (all 7 links 0–6 + complete Firewall 1 future-collapse witness + Firewall 2). |
| `ImmanentChainDynamics.lean` | `L2` Mathlib (`Std 3`: `Classical.choice`, `Quot.sound`, `propext`) | `6` | Inhabited phase-transition witnesses (`«短视公地»` `δ=1/2` vs. `«长视公地»` `δ=2/3=gc2DeltaCrit`), `«高阶对称收敛与分岔律»` (`APS` + `Willems` small-gain dichotomy), `«深层透传与退化崩塌二分»` (`PassThrough` depth-uniform floor vs. contractive expected-stopping-time competing-clocks collapse + necessary-not-sufficient conduit wall), `«语境切换与主动私探定量分离»` (`WaldChernoff` + `Ville` Jeffreys/KT e-process on the binary observation branch), and cross-pillar quantitative ledger `«定量内在因果通链总纲»`. |

## Verification

```bash
cd experiments/integrated-correction/general-framework/generative-basis/lean/immanent-chain
python3 -B -O check_immanent_chain.py
python3 -B -O -m unittest test_immanent_chain_tampers.py -v
```

`check_immanent_chain.py` compiles both unmodified `.lean` files via `lake +leanprover/lean4:v4.30.0-rc2 env lean`, runs a full Lean kernel `Lean.collectAxioms` / `env.header.moduleData` / `isExtern` / `getImplementedBy?` / `isUnsafe` / inductive-parent ownership audit over **every** constant & import registered to each module (`env.getModuleIdxFor?`), checks frozen paths untouched via `git diff --name-only main...HEAD`, executes the `7`-test negative tamper suite (`test_immanent_chain_tampers.py`) before setting `tampers_checked: true`, and writes SHA-256 bound receipt `immanent-chain-verification.json`.
