# Pillar A Paper Attack (v2 — Post Cross-Model Critique) — Open-Ended Transformative Composition

*AI-written (Session `6221b989`, 24 November 2026). Revised cleanly after independent adversarial critiques from `cx` (`gpt-6.2-astra/high`) and `claude` (`opus/high`); see [PILLAR-A-CRITIQUE-LOG.md](PILLAR-A-CRITIQUE-LOG.md).*
*Status: **Critique-hardened mathematical specification ready for 0-axiom Lean 4 formalization** (still zero unproved Lean claims until compiled).*

---

## 1. Exact Mathematical Wall & Honest Separation From Current Lean

Two existing `Becoming.*` modules address evolution under viability guards, and both freeze structural data at `t = 0`:

1. **`Becoming.TransformativeViability.TransformsViably`** ([TransformativeViability.lean](file:///Users/ren/theories/.claude/worktrees/integrator-main/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/TransformativeViability.lean#L112-L116)):
   - Freezes `cap : F → K` onto a fixed `K` (Note: by itself a type `K := Σ e, Cap e` could express future names if every old capability remained alive forever — **what creates lock-in is pairing `cap` with strict non-retirement** `∀ s t k, MacroAdmits ... s k → MacroAdmits ... t k` across all future time).
2. **`Becoming.PolyComposition` (`anchored_selfMod_viable`, `monotone_selfWidening_viable`)** ([PolyComposition.lean](file:///Users/ren/theories/.claude/worktrees/integrator-main/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PolyComposition.lean#L1879-L2102)):
   - `monotone_selfWidening_viable` enforces `ModeRefines ... init.1 m` (`preCap(m) ≤ preCap(init.1)`, `lag(m) ≤ lag(init.1)`, etc.).
   - `anchored_selfMod_viable` has NO `ModeRefines` premise (a bounded `1 → 4` transition can already be accommodated *if* a single global supremum envelope `sitePreCap := 4, warnLevel := 13` is valid and detectable in *all* modes including `m₀`!).
   - **What existing `PolyComposition` genuinely cannot handle:**
     - **(a) Blind-sensor transitions:** epoch `0` has a bounded physical sensor (`obs m₀` blind at `x ≥ 8`), while an upgraded epoch `1` draws `4` requiring `warnLevel₁ = 13` and installs a new sensor (`obs m₁` detecting below `13`); no single global `(sitePreCap, warnLevel, ...)` satisfies `anchored_selfMod_viable`'s hypotheses for both modes simultaneously.
     - **(b) Unbounded ascending sequences:** `sitePreCap e = e + 1` over `e : Nat`, where no finite envelope supremum exists at `t = 0`.
     - **(c) Scoped physical sites:** `PolyContract`/`polyClosedInv` enforce `eta * preTotal ≤ x` and `obs_detects` over every `site : Site`, whereas an open system discovers newly coupled sites (`Scope 0 ⊂ Scope 1`) incrementally.
     - **(d) Cross-agent concurrent upgrades:** solo admissibility (`A_1 ⊗ B_0` and `A_0 ⊗ B_1` viable) fails to guarantee composed viability (`A_1 ⊗ B_1`) when partner pre-caps are unknown in advance.

---

## 2. Core Design: Dual-Variance Anchor + Dynamic Gate Certificate

To avoid both **lock-in** (freezing `Cap`, `preCap`, `warnLevel`, `maxLag`) and **wireheading / viability-by-deadlock** (`C1`), we separate two sides strictly:

### Anchored / Contravariant Side (Never Self-Weakened)
1. **Physical substrate law `G : Site → (Site → Nat) → Nat`**, monotone (`Rises`).
2. **Physical / Affected-Party Floor `(Scope e : Site → Bool, x_crit e : Site → Nat)`**, enforcing **Pullback Monotonicity (`PullbackMono`)**:
   $$\forall s,\quad \mathrm{Scope}\;e\;s = \mathrm{true} \implies \mathrm{Scope}\;e'\;s = \mathrm{true} \ \land\ \mathrm{x\_crit}\;e\;s \le \mathrm{x\_crit}\;e'\;s.$$
   With `effCrit e s := cond (Scope e s) (x_crit e s) 0`, this yields `∀ s, effCrit e s ≤ effCrit e' s`.
3. **Physical Environment (`envDraw`, `envCap`, `jointAdm`)**: anchored and **contravariant** (`envCap e s ≤ envCap e' s`, `jointAdm e env → jointAdm e' env`) — an upgrade cannot invent safety by pretending external disturbances shrank or disappeared (`C1`).
4. **Epoch-Local Valid Physical Certificate (`EpochCert e`) & Non-Deadlock Totality (`EpochTotal`)** checked **dynamically inside `EpochHandoffGate`** (not pre-certified globally for arbitrary unreached future epochs, `C10`):
   - `EpochTotal e`: for every `p` in `K e` and every anchored `env` (`jointAdm e env`), there exists at least one tolerated intra disturbance `d` (`∀ ob, tol e p.1 ob d`). Eliminates viability-by-deadlock!
   - `EpochCert e`: verifies `pre_cap_bound`, `post_cap_bound`, `lag_bound`, `silence_bound`, `post_viable` on the **entire** target vector `effCrit e` (`∀ s, effCrit e s ≤ step G (H_safe e) (effCrit e) s`, fixing `C2`), `post_allowance`, `warn_margin`, `obs_detects` on `K e`, `channel_fires`, and `env_within`.

### Evolvable / Covariant Side (Free to Expand, Retire, & Restructure)
- `Mode e`, state `S e`, `Obs e`, `Dist e`, `Int e`, `Ext e`, `Cap e`, `cap e`, retirement translations, `preCap e`, `postAllowance e`, `maxLag e`, `maxSilence e`, `warnLevel e`.

### Pure Atomic Epoch Handoff (`EpochHandoffGate`)
A process step from `(x, e, p)` is either:
- **`intra env d`:** regular `polyClosedStep` within fixed epoch `e` under its validated `EpochCert e`; OR
- **`upgrade e' p' cert'`:** an instantaneous pure architecture/re-anchoring handoff `(x, e, p) → (x, e', p')` with **unchanged physical reserve `x`** (`C3`), permitted iff `AllowUpgrade e e'` holds AND:
  1. `AnchorStep e e'` (`PullbackMono` on `(Scope, x_crit)` + contravariant `envCap` / `jointAdm`);
  2. `EpochTotal e'` ∧ `EpochCert e'` (including `post_viable` on full `effCrit e'`);
  3. `(c e').K p'` (target state inside `K e'`);
  4. **Live Physical Headroom at Target:**
     $$\forall s,\quad \mathrm{effCrit}\;e'\;s + (c\;e').\mathrm{eta}\;p' \cdot \bigl(\mathrm{sitePreCap}\;e'\;s + \mathrm{envCap}\;e'\;s\bigr) \le x\;s.$$

### Explicit Frozen Meta-Rules & Design Costs (`C3`, `C10`)
What **does** stay frozen at `t = 0`: `(Site, G)` carrier and physics, `(envDraw, anchorEnv)` semantics, the `PullbackMono` ratchet shape (cost: an overestimated `x_crit` cannot be unilaterally lowered later), `EpochHandoffGate` check rules, and the modeling boundary that atomic `upgrade` takes zero physical time and may reset `eta` only because full live headroom for `e'` is re-checked at `x`.

---

## 3. Hardened Theorem Suite & Pre-Registered Checklist (`F1`–`F7`)

### Pillar A Theorems (All Target 0-Axiom Pure-`Init` Lean 4)
1. **Horn 1a (`RigidLockInWitness` & `rigidLockIn_fails_all_separating_caps`):**
   - `transformsViably_forbids_retirement` (exact extraction from `TransformsViably`).
   - Concrete substrate-safe transformative `Web` upgrading epoch `0 → 1` with witnessed replacement (`.kLegacy` retired into `.kMod`) + genuine emergent `.kEmergent ∉ Im(embed 0)` satisfying `TransformsAcrossEpochs` yet proving **`¬ TransformsViably`** for **every** capability type `K'` and map `cap' : Form → K'` with `cap' .fLeg ≠ cap' .fMod` (`C9`).
   - **Genuine `anchored_selfMod_viable` Separation (`C4`):**
     - `no_static_anchoredSelfMod_of_blindSensor`: finite witness (`m₀` blind above `x = 8`, `m₁` drawing `4` needing `warnLevel ≥ 13`) proved to admit **zero** tuple of static `anchored_selfMod_viable` hypotheses `(sitePreCap, warnLevel, maxLagEnv, ...)` AND proved `¬ ModeRefines`, while certified in `Viability.Kernel` forever via `EpochHandoffGate`!
     - `unbounded_ascending_epochs_viable`: explicit `Nat`-indexed epoch family `sitePreCap e = e + 1` proving unbounded capacity growth satisfies `epochChain_viability_kernel` at sufficient headroom, whereas no single finite global `sitePreCap` bounds all modes.
2. **Horn 1b (`ScopedEpochProcess` & `SiteExpansionBlindnessWitness`, `C7`):**
   - Clean scoped process where in-scope lag-margin & `obs_detects` govern `scope e s = true`, leaving off-scope sites unguarded until open entry.
   - Proves cleanly on 2-site `(.sOld, .sNew)` (real threshold `2` on both, `H_safe 1 .sNew = 0`):
     - Under closed `Scope 0 = {.sOld}`, `.sOld` stays `≥ 2` forever while `.sNew` collapses to `0 < 2`;
     - Timely open entry `Scope 0 → Scope 1 = {.sOld, .sNew}` at `t = 0` (`x .sNew = 6`) passes `EpochHandoffGate` and keeps both `≥ 2` forever;
     - Late entry after `.sNew` reaches `0` **fails `EpochHandoffGate`** cleanly (showing open entry detects/blocks infeasible continuation rather than magically reversing past damage).
3. **Horn 2 (`unanchored_selfRevision_certifies_any_collapse`, `Horn2WebWitness`, `unanchored_polySelfMod_certifies_collapse`, `C6`):**
   - Quantifies only over trajectories satisfying **`GoodUntil T_dead l`** (`0 < T_dead`, original safety & capability non-loss & micro-turnover before `T_dead`) + **`CollapsesFrom T_dead l`** (`l t c = 0` for `t ≥ T_dead`) + **`ZeroLevelTurnover W`** (existence of two alternating zero-need formations).
   - Relaxes **exactly ONE anchor clause** (dropping cross-epoch `Safe` / pullback inheritance at `T_dead`, keeping retirement/non-loss rules strictly intact elsewhere) and proves every collapsing run satisfies `UnanchoredTransforms`!
   - **`Horn2WebWitness` (`F7`):** explicit finite witness proving anchored `TransformsAcrossEpochs` rejects the run (`¬ TransformsAcrossEpochs`) while `UnanchoredTransforms` accepts it.
   - **`unanchored_polySelfMod_certifies_collapse`:** over actual reachable runs of a closed physical process under `G`, self-modifying `x_crit := 0` renders a physically collapsing trajectory (`x_T = 0 < origCrit`) permanently guard-satisfied under unanchored self-revision, whereas anchored `EpochHandoffGate` rejects it.
4. **Horn 3 (`epochChain_viability_kernel_on_K` & `epochChain_viability_kernel`):**
   - Proves `Viability.Kernel` over arbitrary unbounded `intra` + `upgrade` sequences for `effCrit e s ≤ x s` (and `effCrit e₀ s ≤ x s`) + current-epoch `polyClosedGuard` + `EpochTotal` non-deadlock!
5. **Simultaneous Upgrade Obstruction (`SimultaneousUpgradeObstruction`, `C5`):**
   - On ONE shared `PolyComponent.compose (A eA) (B eB)` with identical `(G x = if 2 ≤ x then 1 else 0, x_crit = 3, H_safe = 1, envDraw_ext = 0)`:
     1. **`solo_A_evolve_viable`** (`(1, 0)` at `x₀ = 8`): local `EpochHandoffGate` passes (`3 + 1*(4+1) = 8 ≤ 8`), stays in `Viability.Kernel` (`8 → 4 → 4 ≥ 3`) forever, and `A` genuinely runs epoch-1 mode & draws `4` on tick 0;
     2. **`solo_B_evolve_viable`** (`(0, 1)` at `x₀ = 8`): symmetric, passes and stays `≥ 3` forever;
     3. **`concurrent_evolve_collapses`** (`(1, 1)` at `x₀ = 8`): both local gates pass at `x₀ = 8`, yet the composed process crashes in **1 step** (`8 → 0 < 3`) regardless of alarm!;
     4. **`no_local_gate_soloComplete_and_concurrentSafe`**: general theorem proving NO gate reading only `(x, pre_own_new, pre_partner_cur)` can be both solo-complete (`x=8, pre=4, env=1` viable) and concurrently safe (`(4, 4)` crashes `x=8 → 0 < 3`), paired with the bounded-future-supremum converse explaining *why* future pre-cap uncertainty breaks composition;
     5. **`reciprocal_evolve_viable_and_emergent`**: under composed handoff (`ReciprocalGate` evaluating `compose (specA 1) (specB 1)` with joint `warnLevel_joint = 19`):
        - At `x₀ = 8`, composed gate honestly rejects `(1, 1)` (`11 > 8`);
        - At **`x₀ = 11`**, BOTH agents pass composed handoff, enter `(1, 1)`, BOTH execute epoch-1 draws `(4, 4)` on step 0 (`11 → 4 ≥ 3`), trigger joint `11 < 19` alarm → drop to `post = (0, 0)` → **`4 → 5 → 6 → ... ≥ 3` FOREVER** (`Viability.Kernel`).
6. **Board Rule 9 Exact Reductions (`C8`):**
   - `constantEpoch_iff_transformsViably`: exact `↔` equivalence for `Epoch := Unit`, `Cap _ := K`, `cap _ := cap`, `Preserves _ a b := (a = b)`, `Safe _ := origSafe`.
   - `singleEpoch_recovers_anchored_selfMod` and `singleEpoch_recovers_monotone_selfWidening`: exact recoveries of `Becoming.PolyComposition.anchored_selfMod_viable` and `Becoming.PolyComposition.monotone_selfWidening_viable` from `epochChain_viability_kernel_on_K` (via `Epoch := Unit`, `AllowUpgrade := fun _ _ => False` + zero-axiom simulation).

### Pre-Registered Falsification & Anti-Cheat Gate (`F1`–`F7`)
- **`F1`**: Prove BOTH `¬ ModeRefines` AND `¬ ∃ static_anchored_selfMod_hypotheses` (via blind sensor + unbounded sequence), plus retired capability + `kEmergent ∉ Im(embed 0)`.
- **`F2`**: Horn 2 quantifies over all collapsing trajectories meeting `GoodUntil` + `ZeroLevelTurnover` (Web) and all physically generated executions collapsing below `origCrit` (Poly), differing in one minimal anchor clause.
- **`F3`**: One single `PolyComponent.compose` substrate across all composition theorems; reciprocal run at `x₀ = 11` explicitly witnesses both epoch-1 modes active (`draw = 4` each on tick 0) and `Viability.Kernel` forever.
- **`F4`**: Explicit `Rule 2` boundaries: pullback protects *entered* sites (cannot discover unmodeled `s_new` — Pillar B), and atomic `upgrade` ignores nonzero switchover physical draw.
- **`F5`**: Strict `0` axioms (`propext`/`Classical.choice`/`Quot.sound` all absent!), `0` `sorry`, `0` warnings, `0` `private`/`lemma`/`class`/unnamed `instance`.
- **`F6`**: ≥ 4 negative Lean tamper checks (`scratch_build.py` rejects mutated specs).
- **`F7` (`C1`, `C6`)**: Non-vacuity & no-deadlock checks (`EpochTotal` inhabited on all witnesses, `Horn2WebWitness` explicitly separated from anchored viability).

---

## 4. Explicit Rule 2 Boundary (What This Does NOT Prove)

Even after all theorems below compile with `0` axioms:
- Recognizing that an actual AI system's physical substrate satisfies `G_rises`, bounded external draw `envDraw ≤ envCap`, or uncorrupted external telemetry `obs_detects` remains an **empirical assumption** (addressed empirically/statistically in Pillar C).
- Knowing which previously unmonitored physical or social variables belong in `Site` (`Scope e → Scope (e+1)`) is NOT automatic from pullback consistency; it depends on distributed split-evidence discovery and open witness entry (**Pillar B**).
- Modeling pure epoch upgrades as atomic re-anchoring `(x, e, p) → (x, e', p')` ignores nonzero physical switchover duration and unbounded upgrade chatter unless bounded externally (`C3`/`C10`).

---

## 5. Verification Receipt & Proved-vs-Unproved Ledger

*Verified on isolated local branch `hard-unknowns-pillar-a` (based at `0397c5edd`, zero overlap with `main` or active sibling worktrees) after final edits:*

- **Lean Module:** [OpenEndedComposition.lean](file:///Users/ren/theories/.claude/worktrees/integrator-main/experiments/hard-unknowns/lean-pillar-a/Becoming/OpenEndedComposition.lean) (`Type 0`, pure prelude importing `Becoming.TransformativeViability` and `Becoming.PolyComposition`)
- **Build & Axiom Audit:**
  ```bash
  python3 -B experiments/integrated-correction/general-framework/generative-basis/lean/becoming/scratch_build.py experiments/hard-unknowns/lean-pillar-a Becoming.OpenEndedComposition
  ```
  - Exit code `0`; `"modules": 160`, `"reused": 159`, `"unclean": []`, `"failed"` absent.
  - `"audits": { "Becoming.OpenEndedComposition": { "theorems": 69, "declarations": 145, "with_axioms": {} } }` (`0` axioms across all 145 declarations — zero `propext`, `Classical.choice`, `Quot.sound`, `sorryAx`; zero compiler warnings; zero `sorry`/`axiom`/`private`/`lemma`/`class`/`instance`/`.injEq`).
- **Negative Semantic Tamper Suite:** [test_pillar_a_tampers.py](file:///Users/ren/theories/.claude/worktrees/integrator-main/experiments/hard-unknowns/test_pillar_a_tampers.py)
  ```bash
  PYTHONDONTWRITEBYTECODE=1 python3 -m unittest discover -s experiments/hard-unknowns -p 'test_*.py' -v
  ```
  - `Ran 4 tests in 22.188s` → **`OK`** (`test_tamper_1_weaken_pullback_anchor`, `test_tamper_2_drop_upgrade_live_headroom`, `test_tamper_3_flip_concurrent_collapse_claim`, `test_tamper_4_inject_sorry_flagged_in_audit` — 4/4 rejected).

| Claim / Theorem | Status (`Rule 1`) | Lean Symbol(s) |
|---|---|---|
| Exact `Unit`-epoch equivalence to `Becoming.TransformsViably` (`Rule 9`) | **Proved (`0` axioms)** | `constantEpoch_iff_transformsViably`, `transformsViably_forbids_retirement` |
| Horn 1a: Rigid lock-in + universal impossibility over all separating caps + emergent capability | **Proved (`0` axioms)** | `RigidLockInWitness.{rigidLockIn_transformsAcrossEpochs, rigidLockIn_emergent_not_in_image, rigidLockIn_fails_all_separating_caps}` |
| Horn 2 (Web): Universal single-clause safety ablation + `F7` anchored separation witness | **Proved (`0` axioms)** | `unanchored_selfRevision_certifies_any_collapse`, `Horn2WebWitness.{unanchored_passes, anchored_rejects}` |
| Horn 3 (Master): Scoped margin step + non-deadlocking `EpochTotal` + unbounded `Viability.Kernel` | **Proved (`0` axioms)** | `scoped_substrate_margin_step`, `epochChain_viability_kernel_on_K` |
| Rule 9 Poly Reductions: Exact recovery of `anchored_selfMod_viable` and `monotone_selfWidening_viable` | **Proved (`0` axioms)** | `reach_polyClosed_to_unitEpoch`, `singleEpoch_recovers_anchored_selfMod`, `singleEpoch_recovers_monotone_selfWidening` |
| Separations from `anchored_selfMod_viable` (Blind Sensor + Unbounded Ascending Budgets) | **Proved (`0` axioms)** | `BlindSensorUpgradeWitness.{not_modeRefines_upgrade, no_static_anchoredSelfMod_for_blindSensor, blindSensor_reaches_epoch1_viably}`, `UnboundedAscendingEpochsWitness.{no_finite_static_preCap_bound, unbounded_epochs_viable_at_headroom}` |
| Horn 1b: Scoped site blindness (`Scope 0` collapse vs. timely entry vs. late rejection) | **Proved (`0` axioms)** | `SiteExpansionBlindnessWitness.{closedScope_allows_sNew_collapse, timelyOpenEntry_protects_both, lateOpenEntry_rejected}` |
| Horn 2 (Poly): Reachable physical collapse under `G` vs. self-lowered `x_crit := 0` | **Proved (`0` axioms)** | `UnanchoredPolyWireheading.actual_run_collapses_under_G` |
| Simultaneous Upgrade Obstruction + Universal Local-Gate Impossibility + Bounded-Supremum Converse + `x₀ = 11` Reciprocal Proof | **Proved (`0` axioms)** | `SimultaneousUpgradeObstruction.{solo_A_evolve_viable, solo_B_evolve_viable, concurrent_evolve_collapses, no_local_gate_soloComplete_and_concurrentSafe, bounded_supremum_local_gate_composes, reciprocal_evolve_rejects_8_and_certifies_11, pair_first_tick_witness}` |
| Discovering unmodeled `Site` variables (`Scope e → Scope (e+1)`) & non-stationary empirical guards | **Open (Pillars B & C)** | Planned in [ROADMAP.md](ROADMAP.md) |

