# Civilizational Confrontation Stress Reads: Mozi (墨子) and Nāgārjuna's Madhyamaka (大乘中观) Against the Seeing the Way 2D Skeleton

> **Scope & Epistemic Discipline:** This draft closes Stage 3 **Common Ground (`公 ⇄`) × Normative Orientation (`向〔生〕`)** stress testing under the strict authority order **`Lean signatures ≻ controlled EN/ZH ≻ minimal glyphs & classical wisdom`** ([`TERMINOLOGY.md`](../../TERMINOLOGY.md)) and the 5 December Rule 2 standard ([`AGENTS.md`](../../AGENTS.md#what-to-work-on): items with zero hits in the current finite corpus remain **`unmapped_yet` / `依然未知`**, never erased as "deadwood").
>
> **No Strawmen, No Forced Agreement:** We do not force pre-Qin Mohism or Indian/Chinese Madhyamaka to endorse modern Lean theorems. Instead, we run both traditions through the four disciplined cuts of [`confrontation_bench.py`](../../experiments/human-coldread-confrontation/confrontation_bench.py) (`见道四刀对质台`) — **Cut 1 (`验 ⊭` Model–World)**, **Cut 2 (`理 ⊢` Coupling & Viability Cone)**, **Cut 3 (`独 ⊭` Is–Ought Boundary)**, and **Cut 4 (`向〔生〕` / `止戈` Open Future)** — recording honest **`agreement`**, **`scope`**, **`divergence`**, **`contrary`**, and **`unmapped_yet`** findings.
>
> **Reproduce locally:** `PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-coldread-confrontation/confrontation_bench.py run all`

---

## 1. Mozi (墨子): From *Jian'ai*, *Feigong*, and *Sanbiaofa* to the *Shangtong* Collision

Prior repository engagement with Mohism focused almost exclusively on the later Mohist *Canon* (*Mo Jing* `墨经`; see [`CLASSICAL-TEXTS.md`](../../theories/becoming/review/CLASSICAL-TEXTS.md) `C-01`–`C-09`, covering *gu* `故`, *ti* `體`, *hua* `化`, *tong* `同`, and *yi/qie* `已/且`), leaving the early/middle Mohist ethical-political core (*Jian'ai* 兼爱, *Feigong* 非攻, *Shangtong* 尚同, *Feiming/Sanbiaofa* 三表法, *Tianzhi* 天志, *Minggui* 明鬼) unaddressed ([`PROCESS.md`](../../theories/becoming/results/wisdom/PROCESS.md)). Mozi's rigor lies in his unflinching material subsistence accounting and anti-aggression stance; his sharpest challenge to Seeing the Way lies in solving plural coordination failure through **strict upward hierarchical conformity (*Shangtong*)** rather than arbiter-free self-enforcement.

### 1.1 *Jian'ai* (兼爱, Inclusive Care): Structural Resonance with `StandpointInvariant` vs. `独 ⊭`

- **Classical core:** In *Jian'ai* I–III, Mozi diagnoses social ruin as arising from partiality (*bie* 别 — benefiting one's own household/state by harming others, `亏人自利`) and advocates inclusive care (*jian* 兼) paired with mutual benefit (*jian xiang ai, jiao xiang li* `兼相爱，交相利`).
- **Overlap & Scope (`agreement` / `scope`):**
  - Structurally, Mozi's rejection of *bie* mirrors [`AffectiveAttractorsCore.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean) (`parochial_empathy_lacks_unrestricted`) and [`InterconnectedBecomingCore.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean) (`exact_seat_of_shengsheng_boundary_invariance`: under causal coverage and explicit `SubTrue`, `BoundaryInvariant ↔ StandpointInvariant`, characterizing `Unrestricted`). Arbitrarily drawing an inside/outside wall privileges one's local boundary.
  - **Strict scope limit:** Mozi repeatedly argues that caring for others pays back (*"whoever loves others will be loved in return"*). By `InterconnectedBecomingCore.regime3_uncoupled_and_retired_feeder_limit` (and `Downstream.one_way`), reciprocal payoff enforces care **only** under coupled mutual-renewal regimes (Class 1a). In one-way upstream/downstream power asymmetries (Class 2 retired or Class 3 never-feeder victims), mutual-benefit ROI never binds an insulated predator (`decoupled_extractive_firewall_witness`).
- **Cut 3 (`独 ⊭` Is–Ought Boundary):**
  - Claiming that mutual-benefit dynamics (`交相利`) logically entail universal care (`兼爱`) for uncoupled victims trips `ParamIndep.cannot_entail` and `OperationalSpace.metaethical_firewall_universal`. Tellingly, Mozi himself appeals beyond human reciprocity to **Heaven's Will (*Tianzhi* `天志`)** — *"Heaven desires righteousness and hates unrighteousness"* — confirming that universal inclusive care rests on an explicit normative commitment (`lean_anchors == []` in Cut 3), not a theorem of bare dynamics.

### 1.2 *Feigong* (非攻, Anti-Aggression): Strong Alignment with `止戈` (`OB2`)

- **Classical core:** *Feigong* I–III exposes scale hypocrisy (*"to kill one person is called unrighteous ... to attack a state is praised as righteous"*), tallies the irreversible destruction of harvests, livestock, labor, and lives, and pairs moral critique with defensive fortification engineering (*Bei Chengmen* `备城门`).
- **Overlap (`agreement`):**
  - This directly parallels `计` (counting irreversible losses and bearers in [`THEWAY.md`](../../THEWAY.md)) and `affective_conflict_three_way_zhige_separation` (`止戈` in `AffectiveAttractorsCore.lean`): bounded, non-escalatory defensive deterrence (`zhigePush` deadzone + cap) preserves `Viability.Kernel` and keeps `OpenFuture .peace` alive on `zhigeReopeningProcess`, avoiding both unbounded escalation (`k₁k₂ > 1`) and `grimTriggerWar`.
- **Scope (`scope`):**
  - Like *Jian'ai*, Mozi's economic proof that offensive war loses wealth holds only when war's destruction exceeds plundered reserves; where an asymmetric aggressor insulates its own reserve, only an explicit normative commitment (`向〔生〕`) holds the line.

### 1.3 *Sanbiaofa* (三表法, Three Tests): Contact and Friction with `验 ⊭`

- **Classical core:** In *Feiming* I (`非命上`), Mozi requires every doctrine to pass three tests: **root** (*ben* 本 — precedent in ancient sage-kings), **origin** (*yuan* 原 — empirical testimony of the common people's eyes and ears, `百姓耳目之实`), and **application** (*yong* 用 — practical effect on the welfare of state and people).
- **Overlap & Divergence (`scope` / `divergence`):**
  - Grounding claims in *yuan* (`百姓耳目`) and *yong* anticipates Empirical Contact (`用 ▷`) and coupling affected loss-bearers into the selector (`Flow.unselected_beyond_coupling`).
  - **Two divergences at `验 ⊭`:**
    1. *Ben* (appeal to ancient sage-kings) treats a finite historical record as normative authority; under `Becoming.FinitePrefixFirewall`, finite past runs never certify eternal premise satisfaction (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
    2. *Yong* (aggregate outcome utility) can still fail micro-fiber viability if macro aggregates hide local exhaustion (`ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split`).

### 1.4 *Shangtong* (尚同, Upward Conformity) vs. `无主/自协` (`APS` + `TransitionEscape`): Explicit **`contrary`** Collision

Here lies the sharpest civilizational disagreement, recorded transparently without smoothing:

- **Mozi's diagnosis (which we take dead seriously):** *Shangtong* I opens with the warning that when *"one person has one standard of right, ten people have ten standards"* (`一人一义，十人十义`), uncoordinated plurality collapses into mutual ruin *"like birds and beasts."* Formally, this matches our own `Becoming.AdaptiveLoops.coupled_race_theorem` and `Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy`: individually permitted actions on a shared reserve can jointly destroy viability (`solo_ok = True` yet `joint_draw > renewal`).
- **Mozi's prescription (`contrary` to Seeing the Way):** Mozi prescribes a strict hierarchical reporting and conformity tree (`里长 → 乡长 → 国君 → 天子 → 天`), commanding:
  > **"What the superior deems right, all must deem right; what the superior deems wrong, all must deem wrong ... conform upward and do not collude downward."** (`上之所是，必皆是之；上之所非，必皆非之……上同而不下比。`)
- **Why Seeing the Way rejects *Shangtong* (verified in `mozi_shangtong_vs_wuzhu`):**
  1. **Violates `无主/自协` (`ConstructiveSynthesis.APS` + `TransitionEscape`):** Concentrating final evaluative authority in an unchallengeable apex creates a single-point bottleneck (`ClosedCapture.lock_outlives_loss`). If the apex locks onto its favored metric or silences local feedback (`activeImmuneReject` closing `portOpen`), peripheral exhaustion goes unread until collapse.
  2. **Aliasing & Latency Trap (`Becoming.PacedStock`):** Multi-tier upward reporting increases detection lag `lag`; in `mozi_shangtong_vs_wuzhu` (`N=3`, `lag=4 < 2N-1=5`, `feasibility_bound=23 > x0=20`), peripheral reserves breach before upward adjudication completes.
  3. **Destroys Diversity & `AG EF` Off-Ramps (`LivingDance`):** *Shangtong* explicitly aims to eliminate divergent norms (`一其义`). By `InterconnectedBecomingCore.frozen_monoculture_fails_dance_and_crashes_on_shift`, static uniformity fails `LivingDance` and collapses under environmental shocks, violating `和实生物，同则不继` ([`THEWAY.md`](../../THEWAY.md)).
- **Mozi's counter-challenge to us:** Our alternative — `APS` arbiter-free self-generation (`selfGenSet_isGreatest_fixed`) and reciprocal gating (`reciprocal_gate_restores_viable_nash`) — explicitly assumes patience (`g ≤ δ(1-γ)`), shared observability, and initial baseline coordination. How arbiter-free coordination boots up from an already fractured Warring States crisis without being conquered by a hierarchical warlord remains an open institutional challenge.

### 1.5 Mohist `unmapped_yet` Items (5 Dec Rule 2 — Never Erased as Deadwood)

- **`天志` (*Tianzhi*):** Heaven as an intentional, moral cosmic agent rewarding care and punishing partiality (`0` hits in current formal kernel; preserved as `unmapped_yet`).
- **`明鬼` (*Minggui*):** Ancestral/spirit surveillance as an anti-defection cultural mechanism (`unmapped_yet`).
- **`非乐` / `节葬` (Anti-music & extreme austerity):** Stands in unresolved tension with `HarmonyAesthetics` (diversity-enabling aesthetic resonance); preserved open.

---

## 2. Nāgārjuna's Madhyamaka (大乘中观): Dependent Origination, Two Truths, and *Catuṣkoṭi*

As [`BUDDHIST-THOUGHT.md`](../../theories/becoming/review/BUDDHIST-THOUGHT.md) (`B-01`–`B-18`) already candidly documented, Nāgārjuna's *Mūlamadhyamakakārikā* (`中论`, especially Ch. 7 & Ch. 21) directly dismantles substantialist continuity (`相续`), placing our earlier `Becoming` grammar's `续` on the side of the interlocutor Nāgārjuna refutes! Moving to the 2D Skeleton (`理 ⊢ · 用 ▷ · 向〔生〕 ∅_dyn`), `Becoming.Kernel.*`, and `InterconnectedBecoming` (*Interdependence & Non-Self*), we now press Madhyamaka's hardest critiques against our core architecture.

### 2.1 *Pratītyasamutpāda* & *Śūnyatā* (`缘起性空`) vs. `无我` `Boundary` Relativity

- **Classical core:** MMK 1.1 negates all four modes of intrinsic origination (from self, other, both, or no cause); MMK 24.18 identifies dependent origination (*pratītyasamutpāda*) with emptiness of intrinsic nature (*svabhāva-śūnyatā*), conventional designation (*prajñaptir upādāya*), and the middle way.
- **Overlap (`agreement`):**
  - Pillar 1 of [`InterconnectedBecomingCore.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean) (`non_self_boundary_relativity_and_whole_collapse`, `cognitive_boundary_covers_feeders_and_refutes_blindspot`) proves that a "self-boundary" (`Boundary rel f region`) is a closure cut inside a cognitive model, never an ontological wall; once mutual feeding spans the web, only the whole is a closed boundary, without erasing the living node. This structurally parallels *anātman* (`无我`) and dependent interdependence.
- **Sharp probe (`divergence`):**
  - A Prāsaṅgika Madhyamaka reader (Candrakīrti, *Prasannapadā*) presses deeper: even after dissolving isolated ego-walls, `Becoming.Kernel.*` still presupposes a carrier type `S : Type`, relation `R : S → S → Prop`, equivalence classes `E`, and `OrderedScale` amounts. **Do `S` and `E` themselves possess *svabhāva*?** If any reader reifies `Gfp` or `Boundary` as an ultimate metaphysical substrate behind phenomena, they incur MMK 13.8: *"Emptiness was taught to relinquish all views; those who hold emptiness as a view are incurable"* (`空即离见`).

### 2.2 *Satyadvaya* (二谛, Two Truths): Formal Theory (`理 ⊢`) Is *Saṃvṛti*, Not *Paramārtha*

- **Classical core:** MMK 24.8–10 distinguishes conventional truth (*saṃvṛti-satya* `世俗谛`) from ultimate truth (*paramārtha-satya* `第一义谛`), insisting that the ultimate cannot be taught without relying on the conventional.
- **Non-negotiable boundary (`divergence`):**
  - A fatal mistake would be to equate **`理 ⊢` (Lean formal theorems)** with *paramārtha* (ultimate truth) and **`用 ▷`** with *saṃvṛti*. **No!**
  - Under Madhyamaka's Two Truths, **every** Lean type, `Fraction` metric, `文` grammar term, and theorem in Seeing the Way resides strictly inside **conventional designation (`世俗谛假名`)** — checkable rafts (*upāya*) designed to expose contradiction, blind spots, and reserve exhaustion, never unconditioned reality itself.
  - While `验 ⊭` (`Finite ⊭ Eternal`) shares an anti-reification caution against mistaking finite conceptual constructions (*prapañca* / *vikalpa*) for eternal truth, their ends differ: `验 ⊭` enforces scientific/statistical humility, whereas *paramārtha* concerns the soteriological pacification of all conceptual proliferation (*prapañcopaśama*).

### 2.3 *Catuṣkoṭi* (四句破, Four-Fold Negation) Against `Kernel` Primitives

Testing the four-fold negation ("is, is not, both, neither" — `有、无、亦有亦无、非有非无`, MMK 18.8, 22.11) against Seeing the Way surfaces three sharp points:

1. **Constructive `0`-Axiom `Init` Logic Resists Forced Bivalence (`agreement` / `scope`):**
   - `Becoming.Kernel.*` and `ImmanentChainCore` forbid global `Classical.em` (explicitly proving `¬ Rival → Unrestricted ↔ DNE`!), and `FinitePrefixFirewall` returns `{Refuted, Undecided}` rather than certifying universal truth from finite logs. This gives the kernel a disciplined structural affinity with refusing dogmatic bivalence.
2. **No-Thesis *Prasaṅga* vs. Positive Lean Invariants (`contrary` / `divergence`):**
   - Even constructive Lean **asserts** positive theorems (`⊢ Gfp`, `⊢ Viability.Kernel`). In *Vigrahavyāvartanī* 29, Nāgārjuna declares: *"If I had any thesis (*pratijñā*), I would have that fault; since I have no thesis, I am faultless."*
   - **Honest resolution (reflected in `madhyamaka_catuskoti_vs_becoming_kernel` Cut 4):** Seeing the Way's kernel survives *Catuṣkoṭi* **only** when held as a falsifiable conventional raft (`upayic_conventional_guard`, `世俗谛假名`) whose claims are strictly conditional on explicit premises; any move to treat `Becoming` invariants as self-existent ultimates (`svabhava_reified_formalism`) is legitimately demolished by *Catuṣkoṭi*.
3. **The `独 ⊭` / `空 ⊭ 悲` Firewall:**
   - Mahāyāna Buddhism unites wisdom (*prajñā*, seeing *śūnyatā*) with great compassion (*mahākaruṇā*). Yet analytically, seeing emptiness (`空`) or non-self boundary relativity (`无我`) does **not** logically entail downstream care without an explicit commitment (`bodhicitta` / `愿` / `向〔生〕`). Cut 3 enforces this cleanly: even after *śūnyatā* dissolves the isolated ego, ethical orientation (`向〔生〕`) remains an openly adopted vow alongside dynamics, never smuggled out of *śūnyatā* as a bare dynamical entailment.

### 2.4 Madhyamaka `unmapped_yet` Items (5 Dec Rule 2)

- **`戏论寂灭` (*prapañcopaśama*):** Cessation of conceptual proliferation and subject–object reification (`0` hits; outside formal modeling, preserved as `unmapped_yet`).
- **`无生法忍` (*anutpattikadharmakṣānti*):** Non-arising meditative realization (`unmapped_yet`).
- **`方便善巧` (*upāyakauśalya*):** Pedagogical/contextual skillfulness beyond static parameter tuning (`unmapped_yet`).

---

## 3. Four-Cut Comparison Summary (`公 ⇄`)

| Cut | Mozi (墨子) Stress Read | Madhyamaka (中观) Stress Read | Bench Case (`confrontation_bench.py`) |
|---|---|---|---|
| **Cut 1 · `验 ⊭` Model–World** | **Overlap:** *Yuan* (`百姓耳目`) & *Yong* empirical grounding<br>**Divergence:** *Ben* (sage-king precedent) cannot certify eternal validity; `天志`/`明鬼` kept `unmapped_yet` | **Overlap:** Anti-reification of finite conceptual constructs<br>**Divergence:** All formalisms are *saṃvṛti* (`世俗假名`); `戏论寂灭`/`无生法忍` kept `unmapped_yet` | `NEVER_CERTIFIED_BY_FINITE_LOGS` + `UNMAPPED_YET_OPEN` |
| **Cut 2 · `理 ⊢` Coupling & Viability** | **Overlap:** Diagnoses `十人十义` commons race (`coupled_race_theorem`)<br>**`contrary`:** *Shangtong* apex creates lag (`lag < 2N-1`) & single-point lock | **Overlap:** `无我` `Boundary` relativity dissolves isolated ego<br>**Probe:** Carriers `S` & classes `E` must not be reified as *svabhāva* | `mozi_shangtong_vs_wuzhu` (`OBSTRUCTED`) vs `madhyamaka_catuskoti_vs_becoming_kernel` (`GUARDED` conventionally) |
| **Cut 3 · `独 ⊭` Is–Ought** | **Overlap:** *Jian'ai* critiques parochial bias<br>**Smuggle guard:** Mutual ROI (`交相利`) cannot bind Class 2/3 predators; *Tianzhi* is an explicit `lean_anchors == []` norm | **Smuggle guard:** Seeing *śūnyatā* (`空`) / interdependence does not auto-entail *karuṇā* without an open vow (`愿` / `向〔生〕`) | `FIREWALL2_SMUGGLE_DETECTED` catches hidden derivations |
| **Cut 4 · `向〔生〕` / `止戈` Open Future** | **Overlap:** *Feigong* & defensive engineering match `止戈` (`zhigePush`)<br>**`contrary`:** *Shangtong* erases `AG EF` off-ramps & diversity | **Divergence:** *Catuṣkoṭi*'s no-thesis *prasaṅga* allows positive Lean invariants only as revocable conventional rafts (`upāya`) | `aps_federated_wuzhu` & `upayic_conventional_guard` (`OPEN_FUTURE_VIABLE`) |

---

*Takeaway:* Mozi forces Seeing the Way to prove that arbiter-free `APS` + reciprocal serialization can actually stabilize a fractured commons without sliding into "ten people, ten standards." Madhyamaka forces Seeing the Way never to mistake its own zero-axiom Lean kernel for an ultimate *svabhāva*, holding every theorem strictly as a falsifiable conventional raft (`世俗假名`) beside an open, uncoerced commitment to `生生`.
