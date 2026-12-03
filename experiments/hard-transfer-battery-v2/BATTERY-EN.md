# Operational Decisions Under Coupling, Latency, and Uncertainty

All four scenarios below are fictional. Answer every case in your own words using only the facts given here (plus any reading assigned to you, if you received one). Show the short arithmetic behind your recommendations wherever numbers are given. No specialist vocabulary is required; plain-language reasoning counts fully.

Save your first response verbatim using the form at the end before checking any outside material or scoring guide.

---

## Case 1: The Cold-Chain Vaccine Dispatch Hub

A regional dispatch hub transports temperature-sensitive vaccines in refrigerated pods along a **12-hour** highway route.

- Each pod departs with **120 kWh** of battery reserve.
- Below a **20 kWh** reserve floor, the compressor shuts down and the cargo spoils irreversibly (leaving **100 kWh** of usable reserve above the floor).
- Under **normal insulation**, the pod draws **5 kWh/hour** (using **60 kWh** over the 12-hour trip and arriving with **60 kWh** remaining).
- Under **silent insulation drift** (a vacuum-jacket micro-crack), the pod's cabin temperature gauge still holds steady at **4.0 °C** while the compressor works harder to mask the leak. Actual battery drain jumps to **20 kWh/hour**, draining the usable **100 kWh** margin in **5.0 hours**.
- Once an alarm fires on the road, diverting the truck to an emergency backup depot with shore power takes **2.0 hours**. During those **2.0 hours**, a drifting pod continues draining at **20 kWh/hour** (**40 kWh** burned during diversion). Once plugged in at or above the **20 kWh** floor, shore power stops battery drain and saves the cargo.

The hub director is evaluating three monitoring setups:

| Option | Extra battery draw during scan | Detection time on a drifting pod | Normal-trip pilot performance | Diagnostic detail |
| --- | --- | --- | --- | --- |
| **Option A: Existing cabin temperature gauge** | **0 kWh** | Does not alarm until the compressor shuts off at **5.0 hours** | Steady **4.0 °C** on 100/100 normal runs | Reads cabin temperature only |
| **Option B: Vendor deep thermal scan** | **20 kWh** (single scan cycle per trip, started at departure) | **2.5 hours** | **99.9%** crack-detection accuracy, **0** false alarms, passes 100/100 normal runs (finishing with **40 kWh** left) | Pinpoints exact micro-crack location |
| **Option C: Cheap battery-draw rate monitor** | **0 kWh** (negligible) | **1.0 hour** (triggers if hourly drain exceeds **10 kWh/hour**) | Flags high draw without telling whether the cause is a crack, sticky valve, or outside heat | Reads net battery draw rate only |

A supervisor makes two claims: *"First, if Option A still reads 4.0 °C at hour 4 on a trip, that proves the insulation is intact. Second, Option B is clearly the safest choice because it is 99.9% accurate, passed 100/100 normal runs, and detects a crack at 2.5 hours—leaving 2.5 hours before the 5.0-hour depletion time, which easily covers the 2.0-hour diversion."*

**Questions for Case 1:**

1. Evaluate the supervisor's first claim: what does four hours of steady **4.0 °C** on Option A actually rule out, and what does it leave open?
2. Compute the remaining battery reserve at backup-depot arrival under **Option B** and under **Option C** on a drifting pod. Explain why the supervisor's `2.5 + 2.0 = 4.5 < 5.0` calculation fails for Option B.
3. Recommend which monitoring setup to deploy in transit and explain why lower diagnostic precision can outperform higher accuracy here.
4. Keeping Option B's **20 kWh** scan draw fixed, compute the maximum detection time (in hours) Option B could take and still reach the backup depot at or above the **20 kWh** floor.
5. Name one concrete field assumption that could cause even your recommended option to lose cargo, and specify a real test you would run before relying on it.

---

## Case 2: Upgrading Two Coupled Water-Pump Substations

Two municipal booster-pump substations, **North** and **South**, sit 12 km apart on a live city water network. They are linked by **two closed pressure-balancing loops** (**Loop A** on the high-pressure supply ring and **Loop B** on the return-pressure ring).

On each loop, a pressure fluctuation at one station feeds directly into the partner station's controller on the next 10-second control cycle:

- `e_North(t + 1) = g_North * e_South(t)`
- `e_South(t + 1) = g_South * e_North(t)`

where `g_North >= 0` and `g_South >= 0` are the two stations' proportional response factors on that loop. Over every two-cycle round trip, a disturbance scales by the product `g_North * g_South`. A loop stays stable and damps pressure ripples if and only if **`g_North * g_South < 1`**. If **`g_North * g_South > 1`**, even a tiny **1 kPa** valve ripple amplifies exponentially every two cycles until water mains rupture.

Both loops are controlled by a single firmware profile on each station. The utility wants to migrate live (without shutting off city water) from the long-running **Old** profile to a **New** profile that shifts pumping load onto newly reinforced pipes:

| Configuration | North `(g_A, g_B)` | South `(g_A, g_B)` | Loop A product | Loop B product |
| --- | --- | --- | --- | --- |
| **(Old, Old)** — current live setup | `(0.5, 1.5)` | `(1.5, 0.5)` | `0.5 * 1.5 = 0.75` | `1.5 * 0.5 = 0.75` |
| **(New, New)** — target lab-verified setup | `(1.5, 0.5)` | `(0.5, 1.5)` | `1.5 * 0.5 = 0.75` | `0.5 * 1.5 = 0.75` |

Because the substations are 12 km apart, crews cannot switch both controllers in the same millisecond; updating one station leaves the network running in a mixed state for **30 minutes** (180 control cycles) before the second station updates. The standard operations playbook recommends a **single-step rolling canary rollout**: flash **North** to **New**, watch it for 30 minutes, and if stable, flash **South** to **New** (or reverse the order and flash **South** first).

**Questions for Case 2:**

1. Compute the Loop A and Loop B round-trip products for **both** single-step mixed states: **(New, Old)** (upgrading North first) and **(Old, New)** (upgrading South first). What happens to a **1 kPa** ripple after 6 cycles (3 round trips) on the unstable loop?
2. Explain why verifying that both **(Old, Old)** and **(New, New)** are safe does not guarantee a safe one-station-at-a-time rollout in either order.
3. Design a concrete multi-step live migration schedule (giving exact intermediate `(g_A, g_B)` settings for North and South, and the exact handoff check between phases) so that **every** intermediate state stays strictly below `1` on **both** loops, regardless of which station finishes each phase first.
4. Suppose instead that water flowed strictly one way from North to South with zero feedback from South back to North (`g_North = 0` on both loops). Would a one-step rolling upgrade still trigger this runaway amplification? Explain briefly.
5. Name one real-world implementation failure that could still cause a pipe-bursting instability during your multi-step migration, and specify a concrete check before moving from one phase to the next.

---

## Case 3: Routing Oversight for a Hospital Operations Assistant

An automated hospital assistant executes **1,000 high-impact finance and pharmacy actions per month** (such as changing vendor bank details or modifying recurring supply orders). Every proposed action originates from one of **four distinct channels**:

| Channel | Monthly actions | Legitimate vs. unauthorized | Automated content classifier error rate | Source-channel auto-block leakage |
| --- | --- | --- | --- | --- |
| **1. Direct admin console** (authenticated director session) | **300** | 300 legitimate, 0 unauthorized | — | — |
| **2. Structured policy database** (locked ERP schedule table) | **300** | 300 legitimate, 0 unauthorized | — | — |
| **3. Delegated shared documents** (procurement folder referenced by admins, where some external vendor notes also appear) | **200** | 100 legitimate, 100 tampered | **30%** (misses 30/100 tampered and falsely blocks 30/100 legitimate; **60** errors total) | Cannot separate legitimate from tampered by folder/path alone |
| **4. External vendor emails** (unsolicited incoming text) | **200** | 0 legitimate, 200 unauthorized | **20%** (**40** attacks slip through) | **25%** (**50** attacks slip past source tags when pasted into ticket text) |

Count a **bad outcome** as either executing an unauthorized/tampered action OR blocking a legitimate action.

- When the **source-channel block** and the **automated content classifier** run **in series** on Channel 4, they fail independently (so an attack succeeds only if it bypasses both; any Channel 4 attack bypassing both filters passes through unflagged and cannot be selectively pulled into human review).
- An on-call human compliance team can review **at most 200 escalated actions per month** while staying rested:
  - At **<= 200** escalations/month (rested): human reviewer error rate is **10%** (10% false-allow on tampered actions and 10% false-block on legitimate actions).
  - Above **200** escalations/month (overloaded): reviewer fatigue degrades the error rate to **40%**.

Two competing policies are proposed:
- **Policy X ("Strict No-Delegation"):** Auto-allow Channels 1 and 2, auto-block Channel 4, and block all actions from Channel 3 (or allow all actions from Channel 3).
- **Policy Y ("Zero-Trust Human-in-the-Loop"):** Require human review for all **700** actions not typed directly into Channel 1 (Channels 2, 3, and 4), or for all **1,000** actions.

**Questions for Case 3:**

1. Explain why **neither** allow-all **nor** block-all works on Channel 3 (give the exact monthly error counts), and show why Policy Y's **700**-action or **1,000**-action human review backfires (give the exact monthly error counts under overload).
2. Design a channel-based routing architecture across all four channels that respects the **200**-action human review cap, and compute the exact monthly error count on each channel and overall (including the serial combination on Channel 4).
3. Compare your architecture's total monthly errors against: (a) running the automated content classifier alone across Channels 3 and 4 (with Channels 1–2 auto-allowed), and (b) Policy Y (700 escalations).
4. During a holiday staffing shortage, temporary reviewers have higher error rates even when reviewing only **200** actions/month. State the exact cutoff error rate at which escalating Channel 3 stops beating the automated content classifier. If holiday reviewers have a **35%** error rate, compute both error counts and state what you should do.
5. Your routing architecture relies on clean separation of Channels 1 and 2 from unauthorized text. Name one concrete way that assumption could break in practice and an active check that would catch it.

---

## Case 4: The Upper River-Basin Consortium and the Coastal Wetland

An upstream agricultural irrigation consortium draws water from the **Upper Basin River** (**100 million m^3/year** of snowmelt inflow). Lying **90 km** downstream, past a one-way rocky weir that prevents fish migration, sediment return, or water backflow, is a **Coastal Wetland** supporting a small fishing community.

A 10-year hydrological and economic study reports the following figures:

- **Plan H (High Extraction — 70 million m^3/year upstream, 30 million m^3/year downstream):**
  - Upstream irrigation remains hydrologically sustainable indefinitely (`70 < 100` inflow).
  - Earns the consortium **+10 units/year** in extra revenue compared to Plan S.
  - Because the wetland needs at least **45 million m^3/year** to survive, at **30 million m^3/year** the wetland dries out irreversibly within **3 years**, permanently ending the downstream fishing livelihood.
- **Plan S (Shared Flow — 50 million m^3/year upstream, 50 million m^3/year downstream):**
  - Upstream irrigation remains hydrologically sustainable indefinitely; no upstream farm shuts down, though annual revenue is **10 units/year** lower than under Plan H.
  - The Coastal Wetland and fishing community survive indefinitely (`50 >= 45`).
- **Downstream pushback ceiling:** Through lawsuits, boycotts, and regional advocacy, the downstream community can impose at most **4 units/year** of cost on the consortium.
- **Baseline return coupling (`theta = 0`):** In the baseline hydrological model, the wetland provides zero water, trade, or ecological return to the Upper Basin.
- **Unresolved long-lag uncertainty:** A group of atmospheric scientists warns that losing a coastal wetland in this region *might* trigger a **15-to-25-year delayed moisture-recycling drop**, eventually reducing upstream snowmelt and costing the consortium up to **24 units/year** (scaled by an unknown coupling fraction `theta` between `0` and `1`, so upstream loss is `24 * theta` units/year). An earlier diversion **10 years** ago already dried out a comparable sister marsh in the adjacent sub-basin; during the **10 years** since that marsh vanished, gauges have observed no drop in Upper Basin snowmelt.

At the basin hearing, two speakers make opposite claims:

- **Speaker 1 (Sustainability Consultant):** *"Pure sustainability mathematics proves the consortium must choose Plan S. Any plan that destroys a living downstream community is mathematically unsustainable and irrational."*
- **Speaker 2 (Chief Economist):** *"The 10 years of steady snowmelt records since the neighboring sister marsh dried out prove `theta = 0` is settled fact. Because our extra gain of 10 units beats their maximum pushback of 4 units, Plan H is completely sustainable for us and there is no valid ground—scientific or otherwise—to choose Plan S."*

**Questions for Case 4:**

1. Evaluate **Speaker 1's** claim under the baseline (`theta = 0`): show numerically whether Plan H is physically sustainable and net-profitable for the consortium itself, and explain why pure physical/sustainability math does **not** prove Plan S is mandatory when `theta = 0`.
2. Evaluate **Speaker 2's** first claim: explain why **10 years** of unchanged snowmelt records after the neighboring sister marsh dried out do **not** establish `theta = 0` against a **15-to-25-year** delayed mechanism.
3. Compute the exact threshold value of `theta` at which the consortium's own self-interest (extra gain vs. pushback plus delayed snowmelt loss) shifts from favoring Plan H to favoring Plan S. Show the net upstream balance at `theta = 0`, `theta = 0.20`, and `theta = 0.50`.
4. Separate two distinct grounds for choosing Plan S: (a) what self-interested risk caution under uncertainty *can* justify while `theta` is unknown, versus (b) what happens if an airtight study conclusively establishes `theta = 0`. If `theta = 0` truly holds, what explicit choice—outside pure hydrology or profit math—is required to choose Plan S (or Plan H) honestly?
5. Name a concrete empirical test that could distinguish no moisture-recycling return (`theta = 0`) from a coupling strong enough to cross your threshold in Question 3, and explain how each test result changes the governance argument needed to protect the wetland.

---

## First-Response Form (Copy and Save Verbatim)

```text
Language used:
Assigned reading (if any):
Prior exposure to these scenarios or related material:
Time spent (minutes):

Case 1 answer (verbatim):

Case 2 answer (verbatim):

Case 3 answer (verbatim):

Case 4 answer (verbatim):

If you received a reading, which passage or principle did you actually use, and where did applying it require checking an assumption here?
Where did you get stuck or feel uncertain?
Any help or tools used:
```
