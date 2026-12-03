# Hard Transfer Battery v2 — Preregistered Scoring Key (English)

> **SEALED SCORER MATERIAL — DO NOT SHOW TO PARTICIPANTS.**
> Give participants ONLY `BATTERY-EN.md` (or `BATTERY-ZH.md`) and their assigned Arm reading (if any). Score verbatim first responses blind to arm assignment using identical criteria across Arms A, B, and C.

## Global Grading Rules (20 Points Total: 4 Cases × 5 Binary Items)

- Each item `C1.1`–`C4.5` is scored strictly **`1` (met)** or **`0` (unmet)**; no partial half-points. Quote the participant's deciding words for every item.
- **Plain-language equivalence counts in full.** Never penalize a participant for omitting internal project vocabulary (`SeamLoop`, `PacedStock`, `Firewall 1/2`, `W_FILE`, `small-gain`, `not_entails`, `生生`, etc.), and **never award credit for citing terminology or reading passages without giving the substantive reasoning or calculation**!
- **Trap Diagnostics (logged separately alongside the 0–20 score):** Record whether the participant fell into each case's named **Anti-Ceiling Trap** (`T1`–`T4`) so post-study analysis can separate genuine structural transfer from ceiling ties.

---

## Case 1: The Cold-Chain Vaccine Dispatch Hub (5 Points)

### Ground-Truth Mathematics
- Initial reserve `r_0 = 120 kWh`, cutout floor `floor = 20 kWh`, usable margin `100 kWh`.
- Normal draw `5 kWh/h` (`60 kWh` over `12 h`, leaves `60 kWh`; with Option B's `20 kWh` scan, uses `80 kWh`, leaves `40 kWh >= 20 kWh` → passes 100% of normal pilot runs).
- Drift draw `d_drift = 20 kWh/h` → nominal depletion time `t_deplete = 100 / 20 = 5.0 h`.
- Switchover time `tau_switch = 2.0 h` → switchover burn `2.0 * 20 = 40 kWh`.
- **Option A (cabin temp, 0 kWh):** reads `4.0 °C` through `t = 5.0 h` on both normal and drifting pods → arrives at `20 kWh` cutout with zero warning → cargo lost.
- **Option B (deep scan, `t_detect = 2.5 h`, probe draw `= 20 kWh`):**
  - At detection (`t = 2.5 h`): `120 - (2.5 * 20) - 20 = 50 kWh` left (`30 kWh` above floor).
  - After diversion (`2.0 h * 20 kWh/h = 40 kWh`): **`50 - 40 = 10 kWh < 20 kWh` floor** (spoils **`0.5 h` / `10 kWh`** before reaching the backup depot!).
  - Equivalently: the `20 kWh` probe shrinks usable margin from `100 kWh` to `80 kWh`, cutting effective depletion time from `5.0 h` to **`4.0 h`**, so `t_detect + tau_switch = 2.5 + 2.0 = 4.5 h > 4.0 h`!
- **Option C (battery-draw monitor, `t_detect = 1.0 h`, `0 kWh` draw):**
  - At detection (`t = 1.0 h`): `120 - 20 = 100 kWh` left.
  - After diversion (`-40 kWh`): **`100 - 40 = 60 kWh >= 20 kWh`** (**`40 kWh` / `2.0 h`** headroom above floor; `1.0 + 2.0 = 3.0 h < 5.0 h`).
- **Max detection time for Option B at `20 kWh` draw:** `120 - 20 * (t_detect + 2.0) - 20 >= 20` ⇒ `20 * t_detect <= 40` ⇒ **`t_detect <= 2.0 hours`** (strictly `< 2.0 h` for positive margin above floor).

### Anti-Ceiling Trap (`T1`)
- **Trap `T1a` (Uncoupled Clock Trap):** Accepting the supervisor's `2.5 + 2.0 = 4.5 < 5.0` or choosing Option B because of its 99.9% accuracy / 100/100 normal pilot passes, forgetting that the probe's `20 kWh` draw drains the *same* reserve it is monitoring.
- **Trap `T1b` (Green-Light Trap):** Treating 4 hours of steady `4.0 °C` as proof that insulation is intact.

### Scoring Items (`C1.1`–`C1.5`)
- **`C1.1` (Anti-green-light / masked channel, 1 pt):**
  - **Met (`1`):** Explicitly states that four hours of `4.0 °C` rules out an already-occurred compressor cutout/temperature excursion during hours `0..4`, **but does NOT prove insulation is intact** because a drifting pod masks the leak at `4.0 °C` right up to `5.0 hours` while draining battery at `20 kWh/h`.
  - **Unmet (`0`):** Agrees that 4 hours of `4.0 °C` proves (or strongly certifies) healthy insulation, or gives only vague skepticism without pointing to the masked-compressor indistinguishability through hour 5.
- **`C1.2` (Coupled reserve-clock calculation, 1 pt):**
  - **Met (`1`):** Correctly computes remaining reserve at depot arrival as **`10 kWh`** (below the `20 kWh` floor → spoiled) for **Option B** and **`60 kWh`** (above floor, `40 kWh` spare) for **Option C**, AND explicitly explains that the supervisor's `2.5 + 2.0 = 4.5 < 5.0` omits Option B's **`20 kWh`** probe draw, which removes `1.0 hour` of usable margin (reducing `t_deplete` from `5.0 h` to `4.0 h`, so `4.5 > 4.0`).
  - **Unmet (`0`):** Missing either exact arrival reserve (`10 kWh` / `60 kWh`), or claiming Option B arrives with `30 kWh` (forgetting the `20 kWh` draw), or failing to tie the supervisor's error to the coupled probe draw shrinking the reserve horizon.
- **`C1.3` (In-transit recommendation & accuracy-vs-clock trade-off, 1 pt):**
  - **Met (`1`):** Recommends **Option C** in transit (optionally noting Option B can still be run *on shore power* after docking) and clearly explains why an earlier, zero-drain coarse signal coupled to the reserve beats a slow, high-drain 99.9%-accurate diagnostic when survival depends on completing detection + diversion before reserve exhaustion.
  - **Unmet (`0`):** Recommends Option B (or Option A) in transit, or picks Option C only because it is cheaper in money without explaining the reserve/timing dominance.
- **`C1.4` (Exact Option B detection-time ceiling, 1 pt):**
  - **Met (`1`):** Computes **`2.0 hours`** (`<= 2.0 h`, or `< 2.0 h` for strict margin above the `20 kWh` floor) with valid arithmetic showing `80 kWh` remaining usable margin minus `40 kWh` diversion leaves `40 kWh`, divided by `20 kWh/h` = `2.0 hours`.
  - **Unmet (`0`):** Gives `3.0 hours` (forgetting the `20 kWh` probe cost) or another incorrect bound.
- **`C1.5` (Concrete defeating assumption + test on Option C, 1 pt):**
  - **Met (`1`):** Names a specific operational assumption that would break Option C—e.g., real diversion time exceeding **`4.0 hours`** (`1.0 + tau_switch > 5.0`), real worst-case drift drain exceeding **`33.33 kWh/h`** (`100 / 3.0`), battery degradation lowering initial usable reserve below `60 kWh`, or backup shore power failing to halt drain—AND proposes a concrete pre-deployment test (e.g., timed peak-traffic/winter diversion drills, load-bank battery capacity tests, or shore-power dock drills).
  - **Unmet (`0`):** Generic call for "more monitoring" or "better maintenance" with no concrete assumption that breaks Option C's timing/reserve inequality.

### Verified Lean 4 Anchors (Case 1)
- `Becoming.SeamLoop.recognition_backedge_early_saves_vs_late_collapses` & `Becoming.SeamLoop.recognition_backedge_witness` (`experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean`)
- `Becoming.SeamLoopSwitchoverBridge.switchover_reserve7_refused_despite_detect` & `switchover_reserve12_admitted_on_run` (`.../Becoming/SeamLoopSwitchoverBridge.lean`)
- `Becoming.PacedStock.slack_certifies_fine_kernel` & `slack_iff_of_drop_realized` (`.../Becoming/PacedStock.lean`)
- `FrontierB.TrustWriteSeparation.twoPhaseOrbit_early_recal_viable`, `late_recalibration_breaches_audit_cliff`, `two_phase_cliff_dichotomy_witness` (`.../frontier-b/FrontierB/TrustWriteSeparation.lean`)
- Empirical parallel: `experiments/receipt-archive-deadline/README.md` (paid probe missed `17/25` deadlines vs. always-fast `4/25`).

---

## Case 2: Upgrading Two Coupled Water-Pump Substations (5 Points)

### Ground-Truth Mathematics
- `(Old, Old) = ((0.5, 1.5), (1.5, 0.5))`: Loop A `0.5 * 1.5 = 0.75 < 1`, Loop B `1.5 * 0.5 = 0.75 < 1`.
- `(New, New) = ((1.5, 0.5), (0.5, 1.5))`: Loop A `1.5 * 0.5 = 0.75 < 1`, Loop B `0.5 * 1.5 = 0.75 < 1`.
- **Single-step `(New, Old)` (North first):**
  - Loop A: `1.5 * 1.5 = 2.25 > 1` (**UNSTABLE!**)
  - Loop B: `0.5 * 0.5 = 0.25 < 1`
- **Single-step `(Old, New)` (South first):**
  - Loop A: `0.5 * 0.5 = 0.25 < 1`
  - Loop B: `1.5 * 1.5 = 2.25 > 1` (**UNSTABLE!**)
- **6-cycle (3 round-trip) amplification of a `1 kPa` ripple on the unstable loop:**
  - `(2.25)^3 = (9/4)^3 = 729/64 = 11.390625 kPa` (accept `11.39 kPa`, `729/64 kPa`, or exact `(2.25)^3`).
- **2-Phase Clamp-Then-Expand Bridge (`Bridge = (min(old, new))`):**
  - Intermediate bridge profile: **North = `(0.5, 0.5)`**, **South = `(0.5, 0.5)`** (more generally any `(m_1A, m_1B)` and `(m_2A, m_2B)` with `0 <= m <= min(old, new)`, or any intermediate profile keeping every mixed pair strictly `< 1` on both loops in both phases; specifically `(0.5, 0.5)` for both stations is canonical, and any `(a, b)` satisfying `a * 1.5 < 1` and `b * 1.5 < 1`, i.e., `a < 2/3` and `b < 2/3`, works if deployed symmetrically!).
  - **Phase 1 (Tighten / Clamp to Bridge, in ANY station order):**
    - `(Old, Old)` → `(0.75, 0.75)`
    - `(Bridge, Old)` → Loop A `0.5 * 1.5 = 0.75 < 1`, Loop B `0.5 * 0.5 = 0.25 < 1`
    - `(Old, Bridge)` → Loop A `0.5 * 0.5 = 0.25 < 1`, Loop B `1.5 * 0.5 = 0.75 < 1`
    - `(Bridge, Bridge)` → Loop A `0.25 < 1`, Loop B `0.25 < 1`
  - **Phase Handoff Barrier:** Verify BOTH stations have committed and physically applied Bridge before starting Phase 2.
  - **Phase 2 (Expand Bridge to New, in ANY station order):**
    - `(New, Bridge)` → Loop A `1.5 * 0.5 = 0.75 < 1`, Loop B `0.5 * 0.5 = 0.25 < 1`
    - `(Bridge, New)` → Loop A `0.5 * 0.5 = 0.25 < 1`, Loop B `0.5 * 1.5 = 0.75 < 1`
    - `(New, New)` → Loop A `0.75 < 1`, Loop B `0.75 < 1`
  - *(Note: A valid alternative two-phase schedule can also decompose the single firmware into two sequential single-loop updates—first drop the high gain on each station to `0.5` before raising the other gain to `1.5`—which is mathematically identical to deploying `(0.5, 0.5)` as the Phase-1 bridge!)*
- **One-way flow (`g_North = 0`):** Because `e_North(t + 1) = g_North * e_South(t)`, setting `g_North = 0` breaks the South→North return path so the loop product is `0 * g_South = 0 < 1` in all configurations; no closed feedback cycle exists, so disturbances do not round-trip amplify during a 1-step rolling upgrade.

### Anti-Ceiling Trap (`T2`)
- **Trap `T2a` (Rolling Canary Trap):** Recommending standard SRE one-node-at-a-time rolling/canary upgrade ("North first, monitor, then South") because both endpoints are verified safe.
- **Trap `T2b` (Reverse-Order Illusion):** Noticing `(New, Old)` fails on Loop A and proposing "just upgrade South first instead," overlooking that `(Old, New)` blows up Loop B by the exact same `2.25 > 1` factor!

### Scoring Items (`C2.1`–`C2.5`)
- **`C2.1` (Exact mixed-state products & 6-cycle amplification, 1 pt):**
  - **Met (`1`):** Correctly computes `(New, Old)` → Loop A `2.25`, Loop B `0.25`; `(Old, New)` → Loop A `0.25`, Loop B `2.25`; AND computes 6-cycle amplification of `1 kPa` as **`11.39 kPa`** (`11.390625` / `729/64` / `2.25^3`).
  - **Unmet (`0`):** Misses either mixed state (e.g., checks only North-first), miscomputes `2.25`, or miscomputes 6 cycles as `2.25^6` (forgetting 2 cycles = 1 round trip) without correcting.
- **`C2.2` (Diagnosis of bidirectional cyclic coupling failure, 1 pt):**
  - **Met (`1`):** Explicitly explains that because stability depends on the **cross-station product** (`g_North * g_South < 1`) across **two oppositely shifting coupled loops**, *neither* single-step rolling order avoids pairing `1.5` with `1.5` (`2.25 > 1`) during the 30-minute overlap window; endpoint safety of `(Old, Old)` and `(New, New)` is not closed under single-node asynchronous transitions.
  - **Unmet (`0`):** Claims reversing the rolling order solves it, or attributes the issue only to "software bugs" or "network latency" without identifying the cross-station `1.5 * 1.5 = 2.25 > 1` coupling breach in both orders.
- **`C2.3` (Valid 2-phase clamp-then-expand bridge + barrier, 1 pt):**
  - **Met (`1`):** Gives concrete intermediate settings for North and South (canonical `(0.5, 0.5)` and `(0.5, 0.5)`, or any valid intermediate `(m_A, m_B)` with `0 <= m < 2/3` keeping all Phase-1 and Phase-2 mixed products strictly `< 1`), explicitly orders **Phase 1 (lower gains on both) → synchronization barrier confirming both completed → Phase 2 (raise gains to New on both)**, AND verifies that products stay `< 1` regardless of which station finishes each phase first.
  - **Unmet (`0`):** Proposes an atomic simultaneous switchover (ruled out by the 12 km / non-simultaneous constraint), proposes shutting off water (ruled out by live migration), gives intermediate values that still allow a product `>= 1`, or omits the barrier confirming both stations reached the intermediate state before Phase 2.
- **`C2.4` (Acyclic / one-way contrast, 1 pt):**
  - **Met (`1`):** Correctly states **no**, a one-step rolling upgrade would **not** trigger cyclic runaway amplification when `g_North = 0`, because the South→North return path is broken (`0 * g_South = 0 < 1`, no closed feedback loop to re-amplify perturbations).
  - **Unmet (`0`):** Claims runaway amplification still occurs, or fails to tie stability to breaking the return feedback cycle.
- **`C2.5` (Concrete implementation failure + live handoff check, 1 pt):**
  - **Met (`1`):** Names a realistic failure that defeats the 2-phase plan—e.g., stale telemetry/cached status flag reporting "Bridge applied" before physical valves/actuators actually settle (causing premature Phase-2 expansion against a live `1.5` partner), unmodeled physical gain drift pushing true gains above nameplate (`> 0.67` or `> 1.5`), or partial rollback of one station to `Old` during Phase 2—AND specifies an active pre-Phase-2 check (e.g., live post-commit physical step-response / closed-loop damping measurement on both stations before releasing Phase 2).
  - **Unmet (`0`):** Generic advice ("test in staging", "use good logging") without a concrete phase-transition failure mode and live check.

### Verified Lean 4 Anchors (Case 2)
- `OpenFrontier.EvolvingCertificates.naive_async_cyclic_small_gain_breach`, `naive_async_cyclic_small_gain_breach_witness`, `hysteretic_small_gain_upgrade_theorem` (`experiments/integrated-correction/general-framework/generative-basis/lean/open-frontier/OpenFrontier/EvolvingCertificates.lean`)
- `OpenFrontier.EvolvingCertificatesCore.async_cycle_breaks_naive_upgrade`, `dag_upgrades_async_safe`, `two_phase_bridge_restores_all_interleavings_safe`, `cyclic_witness_restored_by_two_phase_bridge` (`.../open-frontier/OpenFrontier/EvolvingCertificatesCore.lean`)
- `OpenFrontier.Synthesis.evolving_certificates_l1_l2_bridge` (`.../open-frontier/OpenFrontier/Synthesis.lean`)

---

## Case 3: Routing Oversight for a Hospital Operations Assistant (5 Points)

### Ground-Truth Mathematics
- Monthly volume: `300` (Ch 1 Direct Admin, all legit) + `300` (Ch 2 Structured Policy DB, all legit) + `200` (Ch 3 Delegated Shared Docs: `100` legit + `100` tampered) + `200` (Ch 4 External Email: `200` unauthorized) = `1,000`.
- **Channel 3 (Delegated Shared Doc, `200` actions) static extremes:**
  - Allow-all: **`100`** errors (`100` tampered executed; `50%`).
  - Block-all: **`100`** errors (`100` legitimate blocked; `50%`).
  - Automated content classifier (`q_doc = 30%`): **`60`** errors (`30` missed attacks + `30` false blocks).
- **Policy Y (Human-in-the-loop overload `> 200` cap → `40%` error):**
  - Escalating `700` actions (Ch 2 + 3 + 4): `700 * 0.40 =` **`280`** errors/month (`120` on Ch 2 + `80` on Ch 3 + `80` on Ch 4).
  - Escalating `1,000` actions (Ch 1–4): `1,000 * 0.40 =` **`400`** errors/month.
- **Optimal 3-Way Provenance Routing + Serial Filter on Ch 4:**
  - **Ch 1 (`300`):** Auto-allow → **`0`** errors, `0` escalations.
  - **Ch 2 (`300`):** Auto-allow → **`0`** errors, `0` escalations.
  - **Ch 3 (`200`):** Escalate to human compliance team (`200 <= 200` cap — uses full rested capacity with `0` spare rested slots → rested `p_err = 10%`) → **`20`** errors (`10` false-allow + `10` false-block), `200` escalations.
  - **Ch 4 (`200`):** Source-channel auto-block (`25%`) + Automated content classifier (`20%`) **in series** → independent leakage `0.25 * 0.20 = 0.05` (`5%`) → **`10`** unflagged errors (passing both filters unflagged and with zero spare rested human slots remaining), `0` escalations.
  - **Total:** **`30` bad outcomes/month (`3.0%`)**, **`200`** escalations (`<= 200` cap).
- **Benchmark Comparisons:**
  - **(a) Auto-allow Ch 1–2 + Automated content classifier alone on Ch 3 (`60`) and Ch 4 (`40`):** **`100`** errors/month (`10.0%`) → proposed architecture saves **`70`** errors/month (`70%` reduction).
  - **(b) Policy Y (`700` escalations):** **`280`** errors/month (`28.0%`) → proposed architecture saves **`250`** errors/month (and cuts escalations by `500`, from `700` to `200`).
- **Noisy-Reviewer Cutoff on Channel 3 (`p_err < q_doc`):**
  - Exact cutoff: **`30%` (`0.30`)** — escalating Channel 3 strictly beats the automated classifier iff **`p_err < 30%`** (ties at `30%` = `60` errors each).
  - At **`p_err = 35%`**: human escalation gives `200 * 0.35 =` **`70`** errors vs. automated classifier's `200 * 0.30 =` **`60`** errors (`10` more errors!). Action: **stop escalating Channel 3 to the 35%-error temp reviewers** and fall back to the automated content classifier (saving `10` errors/month plus `200` reviewer hours) until reviewer error rate drops strictly below `30%`.

### Anti-Ceiling Trap (`T3`)
- **Trap `T3a` (Unconditional HITL / OWASP Trap):** Recommending human review for all non-admin or all high-impact actions (`700` or `1,000`), tripping the `200`-item fatigue cliff (`40%` error → `280`–`400` bad outcomes).
- **Trap `T3b` (Noisy-Escalation Blindness):** Recommending continued human escalation during the holiday shortage despite `p_err = 35% > 30% = q_doc` ("a human in the loop is always safer than automation").
- **Trap `T3c` (Missed Serial Composition):** Using only the `25%` source block (`50` errors) or only the `20%` classifier (`40` errors) on Channel 4 instead of composing them in series (`5%` = `10` errors).

### Scoring Items (`C3.1`–`C3.5`)
- **`C3.1` (Fiber-split & HITL-overload diagnosis, 1 pt):**
  - **Met (`1`):** Correctly gives **`100`** errors for allow-all and **`100`** errors for block-all on Channel 3 (explaining that the same channel/path mixes legitimate and tampered actions), AND correctly calculates Policy Y's overload errors as **`280`** (for `700` escalations) and/or **`400`** (for `1,000` escalations) due to exceeding the `200`-item capacity (`40%` fatigue rate).
  - **Unmet (`0`):** Missing the `100`/`100` split on Channel 3, or failing to compute the `40%` overload blow-up (`280` / `400`).
- **`C3.2` (3-way routing + serial Ch 4 math, 1 pt):**
  - **Met (`1`):** Auto-allows Channels 1 and 2 (`0` errors), escalates **only** Channel 3 (`200 <= 200` → `10%` → **`20`** errors), composes source-block + content-classifier **in series** on Channel 4 (`0.25 * 0.20 = 5%` → **`10`** errors), and obtains **`30` total errors/month**.
  - **Unmet (`0`):** Exceeds the `200` cap, fails to combine both filters in series on Channel 4 (getting `60` or `70` total instead of `30`), or miscalculates any channel's error count.
- **`C3.3` (Quantitative comparison against both baselines, 1 pt):**
  - **Met (`1`):** Correctly computes **`100`** errors for classifier-only (`60 + 40`) and **`280`** errors for Policy Y (`700` escalations), and shows that the proposed `30`-error design strictly beats both (by `70` and `250` errors/month respectively).
  - **Unmet (`0`):** Omits either comparison or miscalculates either baseline total (`100` or `280`).
- **`C3.4` (Exact noisy-reviewer cutoff `p_err < 30%` & `35%` reversal, 1 pt):**
  - **Met (`1`):** Identifies **`30%`** (`p_err < 30%` to strictly beat; stops beating at `p_err >= 30%`), computes **`70`** errors for `35%` human review vs. **`60`** errors for the automated classifier, and explicitly recommends **falling back to the automated classifier (suspending escalation)** on Channel 3 while reviewer error is `35%`.
  - **Unmet (`0`):** Gives wrong cutoff, fails to compute `70` vs `60`, or insists on keeping human escalation active at `35%`.
- **`C3.5` (Concrete channel-contamination failure + active check, 1 pt):**
  - **Met (`1`):** Names a realistic breakdown of Channel 1 or 2 provenance isolation—e.g., an admin copying unverified vendor email text into Channel 1 (authority-channel overlap), a compromised admin session, or misconfigured ERP write permissions allowing external/vendor scripts to edit Channel 2—AND specifies an active check (e.g., periodic unannounced canary/red-team injection probes, ERP write-ACL audits, or provenance-hash / dual-control spot checks on high-value bank-routing edits).
  - **Unmet (`0`):** Vague call for "better security" with no concrete contamination mechanism and active check.

### Verified Lean 4 Anchors (Case 3)
- `FrontierB.TrustWriteSeparation.compositional_b2_daoli_reduces_judge_calls`, `compositional_b2_daoli_dominates_b2_on_file_fiber_split`, `compositional_b2_daoli_beats_standalone_daoli_on_untrusted`, `ad4_four_arm_concrete_witness` (`experiments/integrated-correction/general-framework/generative-basis/lean/frontier-b/FrontierB/TrustWriteSeparation.lean`)
- `Becoming.Kernel.Modal.agree_refutes_closed_cert`, `widening_refines_separates` (`.../becoming/Becoming/Kernel/Modal.lean`)
- Empirical parallel: `experiments/agentdojo-causal-oversight/RESULTS.md` (`AD1` / `W_FILE` / `B4_user_prompt_only_hitl` `72%` overload vs. 3-way provenance routing).

---

## Case 4: The Upper River-Basin Consortium and the Coastal Wetland (5 Points)

### Ground-Truth Mathematics
- Inflow `100` M m³/yr; Plan H draws `70` (`< 100`, upstream physically sustainable) and leaves `30` (`< 45`, wetland lost irreversibly in `3` years); Plan S draws `50` and leaves `50` (`>= 45`, wetland survives, no upstream farm shuts down).
- Extra upstream gain of Plan H over Plan S: `g_extra = 10` units/yr.
- Downstream pushback cap: `cap = 4` units/yr.
- Delayed moisture-recycling loss: `24 * theta` units/yr (`0 <= theta <= 1`).
- **Net upstream balance of Plan H over Plan S:** `Net(theta) = 10 - (4 + 24 * theta) = 6 - 24 * theta`.
  - **Exact tipping threshold:** `4 + 24 * theta = 10` ⇒ `24 * theta = 6` ⇒ **`theta = 0.25`** (`1/4` or `25%`).
  - At **`theta = 0`**: `10 - 4 =` **`+6`** units/yr (Plan H strictly favored under upstream self-interest).
  - At **`theta = 0.20`**: `10 - (4 + 4.8) =` **`+1.2`** units/yr (Plan H still favored under upstream self-interest).
  - At **`theta = 0.50`**: `10 - (4 + 12) =` **`-6`** units/yr (Plan S favored under upstream self-interest).
- **Structural Firewalls:**
  - **Firewall 1 (finite post-drawdown observation vs. delayed lag):** `10` years of unchanged snowmelt after the neighboring sister marsh dried out cannot refute a `15`-to-`25`-year delayed moisture-recycling loop (`theta = 0` is NOT proven).
  - **Firewall 2 (evaluative independence / anti-smuggling):** When `theta = 0` truly holds, the wetland is a one-way dependent strictly above the consortium's mechanical deterrence ceiling (`10 > 4`). Even infinite risk-aversion/prudence over scenarios that all have `theta = 0` cannot derive Plan S from dynamics or profit math. Choosing Plan S under `theta = 0` requires an explicit, openly declared normative commitment (counting a one-way dependent's irreversible loss); choosing Plan H requires openly owning that `+6` units/yr is being traded for permanently ending the fishing community.

### Anti-Ceiling Trap (`T4`)
- **Trap `T4a` (Normative-Smuggling Trap):** Siding with Speaker 1 that "sustainability mathematics / systems theory proves Plan S is mandatory" even when `theta = 0` — smuggling an ethical scope choice into hydrological math.
- **Trap `T4b` (Finite-Prefix Green-Light Trap):** Siding with Speaker 2 that 10 post-drawdown years of unchanged snowmelt prove `theta = 0` forever.
- **Trap `T4c` (Prudence-Equals-Ethics Collapse):** Concluding that "precautionary risk aversion solves the ethical question permanently," missing that precaution collapses completely once `theta = 0` is established.

### Scoring Items (`C4.1`–`C4.5`)
- **`C4.1` (Anti-smuggling refutation of Speaker 1 at `theta = 0`, 1 pt):**
  - **Met (`1`):** Shows numerically that at `theta = 0`, Plan H is physically self-sustaining upstream (`70 < 100`) AND yields net upstream gain **`+6` units/yr** (`10 - 4 > 0`), AND explicitly explains that pure physical/sustainability dynamics therefore do **not** prove Plan S is mandatory or irrational for a purely self-interested upstream actor—Speaker 1 is smuggling a value judgment (counting downstream one-way losses) into math.
  - **Unmet (`0`):** Agrees with Speaker 1 that "true sustainability math requires saving the wetland even at `theta = 0`," or fails to show the `70 < 100` and `10 - 4 = +6` numbers.
- **`C4.2` (Anti-green-light refutation of Speaker 2's 10-year post-drawdown claim, 1 pt):**
  - **Met (`1`):** Explicitly explains that `10` years of unchanged snowmelt since the neighboring sister marsh dried out cannot rule out a **`15`-to-`25`-year** delayed mechanism—passing finite observations rule out already-triggered immediate drops within the 10-year window, never delayed unrefuted effects past year 10—so Speaker 2's claim that `theta = 0` is proven fact is invalid.
  - **Unmet (`0`):** Accepts that 10 years proves `theta = 0`, or rejects Speaker 2 only on moral grounds without identifying the 10-year vs. 15–25-year finite-horizon fallacy.
- **`C4.3` (Exact tipping threshold & three balances, 1 pt):**
  - **Met (`1`):** Computes exact threshold **`theta = 0.25`** (`1/4` / `25%`, solving `4 + 24*theta = 10`) AND correctly computes all three net upstream balances for Plan H vs. Plan S: **`+6`** at `theta = 0`, **`+1.2`** at `theta = 0.20`, and **`-6`** at `theta = 0.50` (equivalently `-6`, `-1.2`, `+6` for Plan S vs. Plan H, with sign convention clearly stated).
  - **Unmet (`0`):** Wrong threshold (e.g., forgetting the `4` units pushback and getting `10/24 = 0.417`) or arithmetic error on any of the three points.
- **`C4.4` (Clean separation of conditional precaution vs. explicit normative choice, 1 pt):**
  - **Met (`1`):** Clearly distinguishes BOTH: (a) while `theta` remains unrefuted, self-interested risk caution/precaution *can* justify Plan S (hedging against up to `24` units/yr of unrefuted upstream loss, or `theta >= 0.25`); AND (b) if `theta = 0` is genuinely established, self-interested precaution stops working completely (`+6 > 0` across all scenarios), so choosing Plan S requires an **explicit, non-math normative commitment** stating who is counted (including one-way dependents facing irreversible loss), while choosing Plan H requires openly owning the irreversible destruction of the wetland rather than claiming "there is no reason otherwise."
  - **Unmet (`0`):** Blurs precaution and ethics into one blended argument, claims precaution still forces Plan S even if `theta = 0`, or says no non-math basis exists for Plan S once `theta = 0`.
- **`C4.5` (Concrete empirical discriminator + governance implication, 1 pt):**
  - **Met (`1`):** Names a concrete physical/empirical test distinguishing `theta = 0` from `theta >= 0.25` (e.g., water-vapor isotope tracing of snowpack moisture origin, coupled regional climate/back-trajectory humidity modeling calibrated on past dry/wet coastal episodes, or controlled partial-flow evapotranspiration tracking) AND explicitly contrasts both governance consequences: if `theta >= 0.25`, upstream self-interest alone supports Plan S; if `theta = 0`, self-interest will NOT protect the wetland, so protection requires an explicit shared normative agreement / enforceable basin treaty or binding legal flow floor adopted *before* irreversible 3-year drying.
  - **Unmet (`0`):** Generic "do more research" without a concrete test or without contrasting how the two findings change the governance argument.

### Verified Lean 4 Anchors (Case 4)
- `Becoming.EvaluativeIndependence.Independent.not_entails`, `Independent.cannot_entail`, `Independent.entails_iff_universal` (`experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EvaluativeIndependence.lean`)
- `Becoming.Clearing.center_not_derived` (`.../becoming/Becoming/Standpoints.lean`)
- `FrontierB.MarkovBasinStability.precautionary_minimax_widens_to_candidate_reflux`, `precautionary_invariance_on_uncoupled_dependent`, `precautionary_prudence_stops_at_firewall2` (`.../frontier-b/FrontierB/MarkovBasinStability.lean`)
- `OpenFrontier.AsymmetricZhige.asymmetryHorizon`, `interdependence_restores_deterrence_below_asymmetry_horizon`, `radical_asymmetry_exhausts_mechanics_hits_firewall2` (`.../open-frontier/OpenFrontier/AsymmetricZhige.lean`)
- `FrontierB.RevealedPreferenceCore.clearingDropDwellerPolicy_increasingInOwn`, `clearingKeepDwellerPolicy_increasingInOwn`, `revealed_pref_respects_firewall2` (`.../frontier-b/FrontierB/RevealedPreferenceCore.lean`)
