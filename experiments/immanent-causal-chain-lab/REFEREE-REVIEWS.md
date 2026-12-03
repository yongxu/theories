# Cross-Model Adversarial Referee Reviews & Remediation Log — Row `JD2`

## Reviewer Roster & Tooling Transparency

| Round | Reviewer | Model / Session | Verdict | Scope |
|---|---|---|---|---|
| **Round 1A** | OpenAI Codex CLI (`cx -m astra -e high --fresh`, read-only) | `gpt-6.2-astra/high` (`01a238b7-5d3b-7a30-ae8b-2616d7455f7a`) | `REVISE` | Independent Lean `v4.30.0-rc2` recompile, `v2.0.0` lab replay, `check_immanent_chain.py`, bilingual maps, companion branch check |
| **Round 1B** | Independent Read-Only `research` Subagent (`pro`) | `gemini-4-hydrogen-tiered-xhigh` (`4aac4b00-df77-4e9d-b0f4-c15c173d7a97`) | `REVISE` | Cold-read adversarial audit of Lean, `check_immanent_chain.py`, `sim_c1..c3`, `run_lab.py`, `daoli_audit.json`, EN/ZH parity, `TESTS.md` / `JD1` citations |
| **Claude CLI Status** | Local Claude Code (`claude` & `.agents/skills/theories-claude/scripts/claude`) | Unavailable (OAuth session expired: `Run claude auth login`) | N/A | Per environment access-control rules, credentials were not modified; two independent model families (`OpenAI Codex gpt-6.2-astra/high` + independent `Pro` cold-read referee) audited all artifacts. |
| **Round 2** | OpenAI Codex CLI (`cx -r 01a238b7-5d3b-7a30-ae8b-2616d7455f7a`, read-only) | `gpt-6.2-astra/high` (`01a238b7-5d3b-7a30-ae8b-2616d7455f7a`) | `REVISE` | Independent Lean `v4.30.0-rc2` recompile (`24` theorems / `218` constants), `v4.0.0` freeze/replay, strict-refinement & handoff-triviality proofs, verifier edge cases, C2/C3 denominators, `TESTS.md` attribution |
| **Round 3** | OpenAI Codex CLI (`cx -r 01a238b7-5d3b-7a30-ae8b-2616d7455f7a`, read-only) | `gpt-6.2-astra/high` (`01a238b7-5d3b-7a30-ae8b-2616d7455f7a`) | `REVISE` (`0` Critical, `1` Moderate, `2` Minor) | Confirmed both Round-2 Critical fixes resolved (`18 []` + `6 Std 3`), all `4` lab outputs byte-for-byte reproduced; flagged `.proof_` classifier shortcut, test-only TV check, and `5b41a4f1e2` vs `dfff7deb5d` result baseline wording |
| **Round 4** | OpenAI Codex CLI (`cx -r 01a238b7-5d3b-7a30-ae8b-2616d7455f7a`, read-only) | `gpt-6.2-astra/high` (`01a238b7-5d3b-7a30-ae8b-2616d7455f7a`) | `REVISE` (`0` Critical, `0` Moderate, `2` Minor) | Confirmed classifier fix (`7/7` tampers, `18 []` + `6 Std 3`) & exact freeze/output chronology; flagged tracer sampling line in `test_03` (`frame.f_lineno == 110` fixes) and `ctor`/`recursor` wording qualification in Round-3 disposition |
| **Round 5** | OpenAI Codex CLI (`cx -r 01a238b7-5d3b-7a30-ae8b-2616d7455f7a`, read-only) | `gpt-6.2-astra/high` (`01a238b7-5d3b-7a30-ae8b-2616d7455f7a`) | **`ACCEPT`** (`0` Critical, `0` Moderate, `0` Minor at `2f241f2e4b`) | Confirmed `test_03` production trace at line 110 (`340/340` equal current-step tuples, `4/4` `-O` OK) and exact `ctor`/`recursor` wording; `git diff --check` clean. *(Final commit records this verdict row only; all Lean, lab, and map files remain bit-for-bit identical to `ACCEPT`ed `2f241f2e4b`.)* |

---

## Round-1 Findings & Itemized Dispositions

### Critical Findings (All Remediated)

1. **[Codex C1 / Pro C2] Uncoupled `∧`-conjunction master theorem & unmerged `JD1` conflation:**
   - *Finding:* `ImmanentChainCore.lean` previously instantiated `«道»` on a trivial `Bool` equality field and `OpenFuture` on a separate `openBoolProcess` starting at `false`, while prose credited `JD2` with plural-sight / joint-execution coupling belonging to unmerged companion `JD1` (`SeeingTheWay`).
   - *Remediation:* Added a genuine **single shared 3-state process** `«三态过程»` (`«和态» | «易态» | «竭态»`), induced field `«三态道场»` (`«道» s ↔ s ≠ «竭态»`), alternating orbit `«三态共行轨»`, and non-trivial revocable handoff `«三态交接过程»` (`«三态» × Bool`), proved flagship **`«共流同道联结定理»`** (`0` axioms `[]`) from the **exact same initial state `«和态» ∈ «道»`** (narrow blindness, widened exactness, eternal `«道»`-orbit, same-start `OpenFuture`, AND revocable handoff preserving `OpenFuture` with every reachable projected state staying inside `«道»`), and explicitly separated `JD2`'s cross-pillar ledger theorems (`«内在因果通链总定理»`, `«定量内在因果通链总纲»`) from unmerged companion `JD1` across both bilingual maps.

2. **[Codex C2 / Pro C1] Rigged / non-unified regime formulas & tautological one-way arithmetic in `sim_c2_bifurcation.py`:**
   - *Finding:* `v2.0.0` changed `coop_val` formulas and drift constants across C2 regimes, broke episodes early on `res_a <= 0 or res_b <= 0`, and hardcoded `+0.45` vs `-0.48` in the one-way downstream arm without agent utility optimization.
   - *Remediation:* Rewrote `sim_c2_bifurcation.py` around **ONE identical stochastic 50-step two-player repeated-game engine** (`play_repeated_commons`, `_choose_action`: fixed stage-game payoffs `g = 0.80`, monitoring `1 - γ = 0.75`, `false_alarm = 0.05`, tremble `ε = 0.02`, belief learning rate `0.20`, full 50-step independent survival tracking), varying ONLY ONE named structural parameter per comparison (`δ`, `q₀`, `c_back`, or `w_other`). Frozen & committed prior to `v4.0.0` held-out execution (`5b41a4f1e2`); honestly preserved **`H-C2-2` as `UNEXPECTED`** (`0.6750` dual survival, `0.5945` fairness, `0.4055` defection — honest metastable partial escape across separatrix `q* = 0.4148` under `25%` monitoring noise and `lr = 0.20`, without post-hoc tuning to chase `9/9`).

3. **[Codex C3] False `indistinguishable_tv = 0` premise in `C3` `SloganRelabelingOnly` & `daoli_audit.json`:**
   - *Finding:* In `v2.0.0`, `SloganRelabelingOnly` retained positive weight on the draining raw signal, invalidating the `indistinguishable_tv = 0` `CONE_UNREFUTABLE_BLIND_SPOT` audit entry.
   - *Remediation:* Rewrote `SloganRelabelingOnly` in `sim_c3_selection_shift.py` to read **strictly the proxy-only quotient** (`coarse_proxy_signal`, zero raw-signal weight at every step) where `proxy_metric` ticks identically `+0.10/step` while `reserve > 3.5`, making `indistinguishable_tv = 0` mathematically exact during the pre-breach facade window.

4. **[Pro C3] Misglossed `SubTrue` premise in Link 5 (`Becoming/Boundaries.lean:117-118`):**
   - *Finding:* Glossing `hSub : ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)` as bare "living self-continuation" obscured that `Boundary rel (center p)` already contains `WithinClosure rel (center p)`.
   - *Remediation:* Updated `ImmanentChainCore.lean` docstrings and both bilingual maps to state explicitly that `hSub` presupposes evaluative significance across everything causally reachable along `rel` (`WithinClosure rel (center p)`), not isolated self-continuation along the empty relation.

5. **[Pro C4 / Codex M3] Hardcoded theorem list, bypassable comment/import scanner, unexecuted tamper check, & hidden `.mk.injEq` `[propext]` in `check_immanent_chain.py`:**
   - *Finding:* `check_immanent_chain.py` audited only a hardcoded list of theorem names, missed `.mk.injEq` `[propext]` compiler helpers and unreferenced `def`s, ran non-nested `/- ... -/` stripping before `--`, missed `private axiom` / `native_decide` / `import all` / `public import`, hardcoded `tampers_checked: True` without running tests, and falsely claimed `Init`-only imports (`Becoming.Kernel.Modal → GenerativeCore → Std`).
   - *Remediation:* Overhauled `check_immanent_chain.py` to: (a) use a proper stateful lexical comment/string stripper; (b) ban `sorry`, `admit`, `axiom` anywhere, `unsafe`, `implemented_by`, `extern`, `native_decide`, `skipKernelTC`, `opaque`, `partial` and parse all import modifiers (`public/private/meta import [all]`); (c) compile each unmodified `.lean` file once to a temporary `.olean` and run a Lean kernel `Lean.collectAxioms` audit over **every constant registered to the module (`env.getModuleIdxFor?`)** regardless of namespace; (d) transparently report compiler-generated `.mk.injEq` `[propext]` helpers separately from strictly `0`-axiom authored theorems/defs; (e) run `git diff --name-only main` frozen-path verification; and (f) execute the expanded `5`-test `test_immanent_chain_tampers.py` (including comment-bypass + `private axiom`, `public import all`, `native_decide`, and unreferenced root-namespace `def` `propext` leak) before writing `tampers_checked: true`. Note: this hardened `.olean` audit also caught and eliminated an accidental `propext` dependency in our new `«三态过程»` wildcard matcher!

---

### Moderate & Minor Findings (All Remediated)

6. **[Codex M1 / Pro M5] `C1` & `C3` mechanism fidelity, independent calibration, strict post-onset Youden's $J$, and `v4.0.0` chronology:**
   - *Remediation:*
     - `sim_c1_species.py`: unified 40-step sensing-latency-control loop across all 8 archetypes (`DolphinCoalition.maya_load = 0.0` synced with `ImmanentChainCore.lean`); `H-C1-2` now explicitly verifies local-animal cross-scale mean `≤ 0.50` (`0.3438`).
     - `sim_c3_selection_shift.py`: genuinely distinct `SituationShiftWidened` stack (paid counterfactual active probe `-0.03/step` + live online KT/Ville e-process + 4-step revocation logic across `35%` benign transient disturbances); independent calibration cohort (`73901..73980`, zero eval-seed leakage) via bisection for `RandomAlarmMatched`; strict post-onset Youden's $J$ (`trigger_step < drain_onset` strictly penalized as `FPR`).
     - Freeze chronology verified in git: `5b41a4f1e2` committed `FREEZE-SPEC.json` (`frozen_utc: 2026-12-02T22:06:00Z`) and simulators **before** running `v4.0.0` held-out seeds (`53001..53080`, `63001..63080`, `73001..73080`). Prior `v1.0.0` (`6/9` accurately counted, archive SHA `cbc5558a...`), `v2.0.0` (`6c3e72b7...`), and `v3.0.0` (`7f97f2d6...`) are archived verbatim. *(Cosmetic note: `run_lab.py` frozen in `5b41a4f1e2` still tags `daoli_audit.json`'s dataset string as `"JD2_C3_v3_heldout_73001_73080"`; left intentionally untouched to preserve strict post-freeze immutability of the runner.)*

7. **[Codex M2] Firewall 1 future-violation clause & Firewall 2 `Unrestricted` vs. `StandpointInvariant` scope:**
   - *Remediation:* Restored the explicit `trBad` collapse clause (`∀ k, ¬ (... T + 1 + k ...)`) in `«内在因果通链总定理»`; corrected both maps so Firewall 2 states `¬ entails Unrestricted` on inhabited carriers (never extending it unconditionally to `StandpointInvariant`, which holds vacuously on a singleton `Pos`).

8. **[Codex M5 / Pro M6 & M9] Individual Lean signature & docstring precision:**
   - *Remediation:* Removed unused `Becoming.Kernel.DissipativeOpen` import; fixed `«生灵型»` docstring (`8` constructors); wired archetype-induced `«观同»` directly into `«有感无言与满言无感之分离»`; invoked `agree_refutes_closed_cert` inside `«智高仍陷自蔽与择盲»`; fixed `PassThrough` glosses (residual bound is **sufficient**; bottleneck bounds **expected stopping time** for error-constrained tests under repeated `depolarizeStep`; pass-through not sufficient alone); separated `OpenFuture` handoff premise (revocability `hRev`) from competing-clocks slack; documented binary-branch (`Bool`) scope of `kt_jeffreys_eprocess_anytime_valid`; documented cross-seed e-process framing of `daoli_audit.json`; updated `test_lab.py` to check `v4.0.0` hashes, determinism, CRN parity, `RESULTS.md`, and `RandomAlarmMatched` (`4/4` `-O` tests pass).

9. **[Pro M7 & M8 / Codex Minor 1 & 2] Stale citations, link count, EN/ZH parity, & wording:**
   - *Remediation:* Replaced deleted `JD1` theorem name `«无彼我易名同见»` with actual `«易名转识道»` (`NonDualityAndWay.lean:124`); removed non-existent `R3_SUB_CADENCE_STEALTH_BURST` and cited only verified `main` `TESTS.md` IDs (`UE31b`, `MQ6`, `UE32`, `ECL-B3`, `RAD-GZIP-1`, `NASL-B5`, `AD1`–`AD3`); standardized **"Seven-Link Immanent Causal Chain (Links 0–6)" / "七环内在因果通链（Link 0–6）"** across Lean, lab, and both maps; brought `IMMANENT-CAUSAL-CHAIN.md` and `.zh.md` into full 5-section structural parity (including the 10-row cross-species comparative table and exact companion branch statuses); corrected `80/80` collapses / `0/80` survivors phrasing and exact C3 arm names (`ContextGatedAI_NarrowProxy` / `ContextGatedAI_PassThrough`). *(Note: `sources/15-codex-theory-conversations/2026-12-03-immanent-causal-chain-full-picture.md` on `main` preserves Ren's verbatim words untouched; its pre-implementation `Reading` note lists draft names superseded by the verified receipt.)*

---

## Round-2 Codex Findings (`dfff7deb5d`) & Itemized Dispositions

### Critical Findings (All Remediated)

1. **[Codex R2-C1] `«通明境»` did not strictly refine `«窄择境»`:**
   - *Finding:* Both observations returned `Bool` and partitioned `«三态»` into incomparable blocks (`«通明境»` merged `«和态»` and `«易态»`, which `«窄择境»` separated).
   - *Remediation:* Upgraded `«三态观测» : «语境» → «三态» → «三态»` (`«窄择境»`: `«和态» ↦ «和态», «竭态» ↦ «和态», «易态» ↦ «易态»`; `«通明境»`: identity `s ↦ s`) and proved **explicit strict refinement** directly inside `«共流同道联结定理»` and `«内在因果通链总定理»` (`∀ x y, «三态境同» .«通明境» x y → «三态境同» .«窄择境» x y`, driving `widening_refines_separates`).

2. **[Codex R2-C2] `«三态交接过程»` was previously equivalent to `«三态过程»` with a free Boolean flag:**
   - *Finding:* Because every base state had a self-loop and both flags were unconstrained, `«三态交接过程».step p () q ↔ «三态过程».step p.1 () q.1` held for all `p, q`; also noted narrow blindness holds on the full 3-state field including unreachable `«竭态»`.
   - *Remediation:* Replaced `«三态交接过程»` with a genuinely restricted delegated mode: `(s, false) → (u, false)` executes base dynamics, `(s, false) → (s, true)` delegates, `(s, true) → (u, true)` allows ONLY `«和态» → «易态»` (forbidding `«易态» → «和态»` while delegated), and `(s, true) → (s, false)` explicitly revokes. Proved explicit non-triviality directly inside `«共流同道联结定理»`: `«三态过程».step .«易态» () .«和态» ∧ ¬ «三态交接过程».step (.«易态», true) () (.«和态», true) ∧ ∀ q, «三态交接过程».step (.«易态», true) () q → q.2 = false` (forcing explicit revocation before returning to `«和态»`). Also added the explicit full-3-state-field vs. reachable-subset clarification in both maps.

### Moderate & Minor Findings (All Remediated)

3. **[Codex R2-M1] Verifier scanner multiline import, spaced `@[ extern ]`, and helper-suffix spoofing:**
   - *Remediation:* Upgraded `check_immanent_chain.py` with (a) cross-line token-stream import scanning AND Lean kernel `env.header.moduleData` import auditing; (b) spaced/multi-attribute regex `@\[[^\]]*\b(?:extern|implemented_by)\b` AND Lean kernel `Lean.isExtern`, `Lean.Compiler.getImplementedBy?`, and `cinfo.isUnsafe` checks; (c) strict inductive-owner check (`env.find? name.getPrefix` / `getPrefix.getPrefix` must be `.inductInfo`) before any source-ranged suffix constant receives compiler-helper classification; (d) `git diff --name-only main...HEAD` branch-scoped frozen check; and (e) `2` new negative tamper tests (`test_06` multiline import + spaced/multi-attr `extern`/`implemented_by`; `test_07` spoofed `theorem fake.injEq := propext Iff.rfl` rejected), bringing the suite to `7/7` passing `-O` tests.

4. **[Codex R2-M2] C2 post-death scoring population, passive B in one-way arms, and Firewall-2 scope:**
   - *Remediation:* Kept frozen `v4.0.0` `FREEZE-SPEC.json`, all three simulators (`sim_c1_species.py`, `sim_c2_bifurcation.py`, `sim_c3_selection_shift.py`), and `run_lab.py` 100% unmodified (`0` diff since freeze commit `5b41a4f1e2`), while the four held-out output artifacts (`results.json`, `RESULTS.md`, `trajectory_audit_spec.json`, `daoli_audit.json`, including `0.5945` and `UNEXPECTED` on `H-C2-2`) were added after the freeze in `dfff7deb5d` and remain `0` diff since `dfff7deb5d`. Explicitly named the C2 scoring population across both maps and `PROTOCOL.md` (`705/4,000` post-death rounds including `458` counted as mutual cooperation; while-both-alive cooperation is `1,920/3,295 = 0.5827`), explicitly noted passive downstream `act_b = True` in `R_ONE_WAY_DOWNSTREAM_*`, and clarified that varying `w_other` illustrates an imposed preference rather than empirically proving Firewall 2.

5. **[Codex R2-M3] Residual prose glosses (EN summary, crosswalk Willems pairing, Dynamics docstring):**
   - *Remediation:* Updated EN summary (`"open a self-generating equilibrium of fairness and restraint"`), separated `SelfGenSet 1` game payoff from the separate Willems dissipative state `x` in `Viability.Kernel` in both EN & ZH crosswalks, and updated `ImmanentChainDynamics.lean:132` docstring to match exact expected-stopping-time error-constrained bounds under repeated `depolarizeStep`.

6. **[Codex R2-Min1 & R2-Min2] C3 calibration/FPR denominator/TV unit test & `AD1`/`AD2`/`AD3` attribution & `gate.py links`:**
   - *Remediation:* Added exact C3 calibration figures (`45/80` vs. `46/80` calibration; `34/80` vs. `52/80` held-out), explicit `FPR = false_alarms / 80` denominator on strict Youden's $J$, explicit `0` revocations note, and production-traced pre-breach `TV = 0` facade assertion in `test_lab.py` (`4/4` `-O` OK); corrected `AD1` (GPT-4o AgentDojo `5/5` defeats) vs. `AD2` (`gpt-6-luna`/`gpt-6-astra` `5/5` primary gates passed, held at `REVISE` under two-family review) vs. `AD3` (compositional two-layer oversight, `6` primary `gpt-6-luna` gates failed, `W_FILE` & `H4_astra` passed); and repointed `6` ephemeral `_process/board/rows/*.md` links to `_process/BECOMING-WORKBOARD.md` so `GATE_JOBS=1 gate.py run --base main --only secrets links` passes cleanly (`0` broken links).

---

## Round-3 Codex Findings (`d1b765f589`) & Itemized Dispositions (`0` Critical, `1` Moderate, `2` Minor)

1. **[Codex R3-Mod1] Source-ranged `.proof_` / `.match_` / `._` name shortcut in `check_immanent_chain.py:is_compiler_helper`:**
   - *Remediation:* Removed the `._` / `.match_` / `.proof_` name-matching bypass from `is_compiler_helper` completely so NO source-ranged theorem, definition, or inductive (`kind ∉ {"ctor", "recursor"}`) without an inductive parent can receive the compiler-helper `propext` allowance (`ctor`/`recursor` kinds remain kernel-reported compiler helpers); expanded `test_07` in `test_immanent_chain_tampers.py` to test both `fake.injEq` and `fake.proof_1` (`propext` spoof rejected under `[]`), and re-verified `check_immanent_chain.py -O` (`passed`, `7/7` tamper tests OK).

2. **[Codex R3-Min1] `test_lab.py` `test_03` duplicated formula instead of exercising production `sim_c3_selection_shift.run_c3_episode`:**
   - *Remediation:* Rewrote `test_03` in `experiments/immanent-causal-chain-lab/tests/test_lab.py` to trace the actual production `sim_c3_selection_shift.run_c3_episode("SloganRelabelingOnly", ...)` at `frame.f_lineno == 110` (immediately after line 109 assigns current-step `slogan_label`) across 20 paired benign-vs-draining runs sharing identical Gaussian noise streams (`340/340` jointly pre-breach current-step comparisons with `reserve > 3.5`), asserting bit-for-bit equality of production `(proxy_metric, coarse_proxy_signal, slogan_label)` while leaving frozen `sim_c3_selection_shift.py` untouched.

3. **[Codex R3-Min2] Provenance baseline wording for held-out outputs in `REFEREE-REVIEWS.md`:**
   - *Remediation:* Corrected item 4 above to distinguish frozen inputs (`FREEZE-SPEC.json`, `sim_c1..c3`, `run_lab.py`: `0` diff since freeze commit `5b41a4f1e2`) from held-out outputs (`results.json`, `RESULTS.md`, `trajectory_audit_spec.json`, `daoli_audit.json`: added post-freeze in `dfff7deb5d`, `0` diff since `dfff7deb5d`).

---

## Round-4 Codex Findings (`726d276c85`) & Itemized Dispositions (`0` Critical, `0` Moderate, `2` Minor)

1. **[Codex R4-Min1] `test_03` tracer sampled before current-step `slogan_label` assignment:**
   - *Remediation:* Scoped the line tracer in `experiments/immanent-causal-chain-lab/tests/test_lab.py` strictly to `frame.f_lineno == 110` (immediately after line 109 assigns current-step `slogan_label` and before line 165 updates `reserve`), verifying all current-step `(proxy_metric, coarse_proxy_signal, slogan_label)` tuples (`4/4` `-O` OK).
2. **[Codex R4-Min2] `ctor` / `recursor` qualification in Round-3 disposition text:**
   - *Remediation:* Qualified item 1 of Round 3 above to specify `kind ∉ {"ctor", "recursor"}` (matching `check_immanent_chain.py:190` verbatim).
