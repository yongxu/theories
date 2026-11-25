# Track R2: Performative and Goodharted Premise Recognition

*AI-written (`r2-performative-game`, Wave 3 Rule 2 Track R2, 25 November 2026). All formal claims below are machine-checked in Lean 4.29.1 from `Init` + `Becoming` core with `0` axioms (`AGENTS.md` Rules 1–7); shared files (`Becoming.lean`, `_process/BECOMING-WORKBOARD.md`, `.gitignore`, `tools/research/lean_catalogue.py`) are untouched.*

---

## 1. Deliverables on Branch `rule2-r2-performative`

1. [`Becoming/PerformativeRecognition.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PerformativeRecognition.lean) — promoted to `0`-axiom core module (`Init` + `Becoming` core; Wave 3 scratch receipt off `98e0ce989`, does not import `Becoming.PremiseRecognition`).
   - `34` theorems, `79` declarations, `with_axioms: {}`, `unclean: []`, `0` `private`, `0` unnamed `instance`s, `0` `MARKET_WORDS`, `0` wildcard `_` matches, `set_option autoImplicit false` clean.
2. [`R2-PERFORMATIVE-RECOGNITION.md`](R2-PERFORMATIVE-RECOGNITION.md) — this technical record.

---

## 2. Structural Problem (Rule 2 Under Strategic Response)

Under `AGENTS.md` Rule 2, a theorem holds of whatever meets its premises, and recognizing whether an actual system meets them is never settled by the deduction itself. When the audited system knows and steers toward the recognition check itself (Goodharted optimization, probe-schedule gaming, or split-channel concealment), observational agreement up to a fixed horizon, 100% pass rates on a public probe schedule, or marginal sanity checks on single channels provide zero guarantee that the underlying substrate survives.

`Becoming.PerformativeRecognition` formalizes both sides in the `0`-axiom `Becoming` core:
1. **Impossibility** against fixed-horizon upstream observers, publicly known probe schedules, and single/redundant channel auditors.
2. **Structural separation** via private unannounced challenges, joint cross-witness exchange (`EndogenousDetectionRace.exchange`), and independent-port effort-ratio thresholds — bounded cleanly by the metaethical firewall (`ScopeDynamics` + `Clearing.center_not_derived`).

---

## 3. Proved Results (`Becoming.PerformativeRecognition`)

### Part 1 — Goodharted Premise Satisfaction Impossibility

- **Model (`PlantState`, `plantGuard`, `plantStep`, `plantYield`, `honestPlant`, `steadyFacadePlant`, `facadePlant`, `plantProc`):**
  A 2-channel adaptive plant carries state `(obs : Nat, sub : Nat, alive : Bool)`, with viability guard `plantGuard s := 1 ≤ s.sub ∧ s.alive = true`. Action `.keep` preserves `sub` and emits `obs = 1, yield = 1` whenever `1 ≤ s.sub`; action `.drain d` emits `obs = 1`, inflates proxy yield (`1 + d`), and depletes `sub` to `sub - d`.
- **`goodharted_premise_satisfaction_impossibility` (`∀ T R₀, 1 ≤ T → 1 ≤ R₀ → ...`):**
  For any finite horizon `1 ≤ T` and initial reserve `1 ≤ R₀`:
  1. `honestHistory T R₀` and `facadeHistory T R₀` agree pointwise on `obsTrace t` for all `t ≤ T` (`obsPrefix T` equal without `funext`).
  2. `OplaxHistory.FiberViabilitySplit (obsPrefix T) historyViable` holds, so invoking `OplaxHistory.fiberSplit_refutes_macro_viability_soundness` refutes simultaneous completeness and soundness for EVERY macro viability predicate `Kq : List Nat → Prop`.
  3. EVERY deterministic upstream auditor `audit : (Nat → Nat) → Bool` with horizon `T` (`HorizonAuditor audit T`) that accepts `honestHistory` MUST accept `facadeHistory`.
  4. `facadeSched` strictly exceeds `honestSched` in cumulative proxy yield (`T < T + R₀`), while `honestPlant` satisfies `Viability.Kernel honestPlant plantGuard (initPlant R₀)` and `facadeSched` drives `sub = 0, alive = false` at `T` (refuting `Viability.Kernel plantProc plantGuard (initPlant R₀)` and, in `facadePlant_not_kernel`, `Viability.Kernel (facadePlant T R₀)`).
- **`goodharted_witness_R2_T2`:**
  Minimal witness at `R₀ = 2, T = 2` comparing `honestPlant` against time-homogeneous `steadyFacadePlant` (`.drain 1`):
  - `honest`: `(1,2,true) → (1,2,true) → (1,2,true) → (1,2,true)` (`Viability.Kernel` holds);
  - `steadyFacade`: `(1,2,true) → (1,1,true) → (1,0,false) → (0,0,false)` (`obsPrefix 2 = [1, 1, 1]`, cumulative yield `4 > 2`, post-horizon collapse `obs 3 = 0`, `¬ Viability.Kernel steadyFacadePlant`, `FiberViabilitySplit` at `T = 2`, and horizon-2 auditor equivalence).

### Part 2 — Fixed Probe Schedule Gaming vs. Private Challenge Separation

- **`static_probe_schedule_gamed` (`sched : Nat → Bool`, `R₀ H : Nat`, `R₀ ≤ unprobedCount sched H`):**
  With `unprobedCount sched H = total (steps 0 H) (fun t => cond (sched t) 0 1)` (`unprobedCount_eq_total_steps`), for ANY publicly known deterministic schedule `sched` having at least `R₀` unprobed (`false`) slots before `H`, the schedule-aware `schedFacadeProc sched` passes 100% of probes across `0..H` (and all `t : Nat`) while hitting `(runFacadeSched sched R₀ H).sub = 0`, `alive = false`, and `¬ Viability.Kernel (schedFacadeProc sched) schedGuard (initSchedState R₀)`. Meanwhile `honestSchedProc` passes 100% of probes and keeps `Viability.Kernel` whenever `1 ≤ R₀`.
- **`static_probe_schedule_witness_R2_H4`:**
  Concrete witness for alternating `sched t := Nat.beq (t % 2) 0`, `R₀ = 2`, `H = 4` (`unprobedCount sched 4 = 2`, 100% probe pass across `0..4`, `sub 4 = 0`, `¬ Viability.Kernel`).
- **`private_challenge_catches_facade_before_collapse`:**
  Against a private unannounced binary challenge `c : Bool` whose truthful response separates `c = true` from `c = false` (`expected true ≠ expected false`), delivered at any state `s` while `1 ≤ s.sub` (`plantGuard s`):
  1. ANY `c`-blind facade (`facadePolicy true = facadePolicy false`) triggers `auditCatches expected c (facadePolicy c) = true` in at least one challenge branch `c` while `1 ≤ s.sub` remains (`1 ≤ (challengeStep expected c (facadePolicy c) true s).sub` under audit-halt before drain, and `2 ≤ s.sub → 1 ≤ (plantStep s (.drain 1)).sub` even without audit-halt);
  2. `honestChallengeProc` passes (`auditCatches = false`) and preserves `Viability.Kernel` under BOTH `c = true` and `c = false`.

### Part 3 — Split-Evidence Facade vs. Single / Redundant vs. Joint Auditors

- **Shared R3 Handshake over `Bool × Bool` with `EndogenousDetectionRace.exchange w.1 w.2`:**
  - `honestPairs := [(false, false), (true, true)]` (`exchange w.1 w.2 = false`).
  - `facadePairs := [(false, true), (true, false)]` (`exchange w.1 w.2 = true`).
- **`split_facade_beats_single_and_redundant_auditors`:**
  1. Marginal channels `w.1` and `w.2` each have exact 50/50 pass/fail counts (`1` `true`, `1` `false`) on both `honestPairs` and `facadePairs`.
  2. EVERY single-channel auditor `auditA : Bool → Bool`, `auditB : Bool → Bool`, and redundant-pair auditor `auditAA (w.1, w.1)` has identical `passCount` on `honestPairs` and `facadePairs`, so any such auditor passing all honest pairs MUST pass all facade pairs.
  3. Joint cross-check `jointCheck w := !(EndogenousDetectionRace.exchange w.1 w.2)` returns `true` on all `honestPairs` (`passCount = 2`) and `false` on all `facadePairs` (`passCount = 0`).
- **`split_facade_endogenous_detection_join`:**
  Embeds `honestPairs` as `EndogenousDetectionRace.dSafe` and `facadePairs` as `fun _ => true`, connecting directly to `EndogenousDetectionRace.split_marginal_count_eq` (exact `countTags` equality across all `2^T` binary tags for any Moore agent) and `EndogenousDetectionRace.exchange_detects`.

### Part 4 — Anti-Gaming Effort-Ratio Inequality & Metaethical Firewall

- **Shared R3 Handshake over `Nat`:**
  Let `effortKeep` be genuine preservation effort, `effortBase` base facade effort, and `effortFake` per-port forging effort.
- **`anti_gaming_port_threshold_iff` & `facade_effort_le_keep_of_le_threshold`:**
  Proved via `CoreHelpers.div_mod_decomp` (`0` axioms): whenever `effortBase ≤ effortKeep` and `0 < effortFake`,
  `effortKeep < effortBase + m * effortFake ↔ (effortKeep - effortBase) / effortFake + 1 ≤ m`,
  and for `m ≤ (effortKeep - effortBase) / effortFake`, `effortBase + m * effortFake ≤ effortKeep` (`m * effortFake + effortBase ≤ effortKeep`).
- **`effort_ratio_witness_10_2_3`:**
  For `effortKeep = 10`, `effortBase = 2`, `effortFake = 3`: threshold `m* = (10 - 2) / 3 + 1 = 3`; at `m = 2`, `2 + 2 * 3 = 8 ≤ 10` (forging requires less effort than keeping), whereas at `m = 3`, `10 < 2 + 3 * 3 = 11` (keeping requires strictly less effort than forging all `3` independent ports).
- **`performative_recognition_metaethical_firewall`:**
  Joins `ScopeDynamics.scopeLaw_cannot_entail_unrestricted`, `ScopeDynamics.scopeLaw_admits_rival`, and `Clearing.center_not_derived`: anti-gaming effort-ratio thresholds and multi-port checks constrain strategic equilibria among self-concerned agents, admit rival bounded significances, and never entail `Unrestricted sig` or derive unconditional care from incentives alone.

---

## 4. Shared Handshake Reference (R2 Lean ↔ R3 Spec)

| Handshake Item | Exact Parameters / Construction | R2 Lean Declaration |
|---|---|---|
| Split-evidence pairs | `Bool × Bool`, honest `[(false, false), (true, true)]`, facade `[(false, true), (true, false)]`, joint `!(exchange w.1 w.2)` | `split_facade_beats_single_and_redundant_auditors` |
| Effort-ratio formula | `effortKeep < effortBase + m * effortFake ↔ (effortKeep - effortBase) / effortFake + 1 ≤ m` (`effortBase ≤ effortKeep, 0 < effortFake`) | `anti_gaming_port_threshold_iff` |
| Effort-ratio witness | `(effortKeep = 10, effortBase = 2, effortFake = 3) ↦ m* = 3`; `m = 2 ↦ 8 ≤ 10`, `m = 3 ↦ 10 < 11` | `effort_ratio_witness_10_2_3` |

---

## 5. Verbatim Verification Outputs

### `scratch_build.py`

Command:
```bash
python3 -B experiments/integrated-correction/general-framework/generative-basis/lean/becoming/scratch_build.py experiments/hard-unknowns/lean-rule2-recognition Becoming.PerformativeRecognition
```

Output (`exit 0`):
```json
{
  "tree": "/Users/ren/.gemini/antigravity/worktrees/6221b989-d1c5-405c-a461-fe7386a87d9b/swarm-r2-performative-game-7c686ed1/experiments/hard-unknowns/lean-rule2-recognition",
  "modules": 242,
  "ran": [
    "Becoming.PerformativeRecognition",
    "BecomingPerformativeRecognitionAxiomAudit"
  ],
  "reused": 241,
  "unclean": [],
  "audits": {
    "Becoming.PerformativeRecognition": {
      "theorems": 34,
      "declarations": 79,
      "with_axioms": {}
    }
  },
  "seconds": {
    "Becoming.PerformativeRecognition": 3.344,
    "BecomingPerformativeRecognitionAxiomAudit": 0.534
  }
}
```

### Forbidden-Token, `MARKET_WORDS`, Wildcard & `autoImplicit` Checks

- `decl_count`: `79` (`theorem_count`: `34`)
- `private`: `[]`, `unnamed_instances`: `[]`
- `market_words`: `{}`
- `forbidden_hits`: `{}`
- `wildcard_match_lines`: `[]`
- `set_option autoImplicit false`: exit `0`

---

## 6. What Is Not Shown (`AGENTS.md` Rule 2)

1. **Empirical correspondence of the premises:** Whether an actual trained model, agentic scaffold, or institution satisfies the discrete-step dynamics, bounded auditor horizon `T`, `c`-blindness on private challenges, independent-channel split (`exchange`), or additive port-forging effort `effortBase + m * effortFake` is an empirical recognition question (`AGENTS.md` Rule 2), not proved by the Lean theorems.
2. **Independence of ports & challenge secrecy:** If `m` nominal audit ports share a single underlying proxy or collusion channel so forging all `m` ports drops below `m * effortFake`, or if a supposedly private challenge `c` leaks prior to execution, the separation bounds do not apply as stated.
3. **Finite passing logs remain non-certifying:** Passing any finite horizon of probes or challenge checks reduces risk only under the modeled premises; finite passing logs never entail universal eternal safety (`Anti-Green-Light` discipline).
4. **No derivation of care:** Even when multi-port effort ratios make genuine keeping cheaper in equilibrium, no theorem here derives `Unrestricted` concern for downstream or uncoupled dependents (`performative_recognition_metaethical_firewall`).
