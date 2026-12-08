# Strategic Struggle, Coalition & Asymmetric Game Dynamics

[中文](STRATEGIC-STRUGGLE-AND-GAME-DYNAMICS.zh.md) · [Formal Kernel](../KERNEL.md) · [Living Lenses](../LIVING-LENSES.md) · [Alignment Foundation](../ALIGNMENT-FOUNDATION.md) · [The Way](../../../THEWAY.md) · [Tests](../../../TESTS.md) · [Record](../results/records/strategic-struggle-coalition-and-asymmetric-games.md) · [Wisdom Pass](../results/wisdom/passes/r-sd1-strategic-struggle/read.json) · [Empirical Lab](../../../experiments/strategic-struggle-dynamics-lab/RESULTS.md)

> **What happens when actors compete without an external arbiter—through coalitions, feints, asymmetric attrition, credible self-binding, and tempo races—and how can a side prevail against an existential threat without locking itself into permanent self-capture?**

This topic maps **Mao Zedong Thought** (*On Contradiction*, *On Practice*, *On Protracted War*, guerrilla/mobile concentration, United Front, and *reason-advantage-restraint*), ***Zhanguoce* / *Guiguzi*** (`合纵连横` and `捭阖`), **classical strategic realism** (*Sunzi*, *Wuzi*, *Simafa*, *Han Feizi*, *Arthaśāstra*, Thucydides, Machiavelli, Clausewitz, Schmitt), and **modern strategic game theory** (coalition core, Colonel Blotto attrition, Bayesian signaling, Schelling commitment & deterrence, OODA tempo, and victor self-capture) onto the repository's **Four Irreducible Pillars (`P1`–`P4`)**, **Constructive Dual (`构 ⊤`)**, and **Epistemic Guardrail (`理 ⊢ / 验 ⊭ / 用 ▷ / 独 ⊭ / 向〔生〕 / 公 ⇄`)**.

---

## 1. Unified Coordinate Map: One Root Tension Across Four Pillars & Dual Gates

Every strategic struggle sits inside the repository's single root tension (`一动`): **finite boundary formation** (*coalition pacts, intelligence probes, front-line concentrations, commitment cutoffs, emergency rules*) ↔ **unbounded relational web** (*hidden adversary types, multi-front spillovers, middle-force defections, execution friction, post-victory regime shifts*).

| Pillar / Gate | Strategic Struggle Mechanism | Block (`阻 ⊥`) / Pathology | Construct (`构 ⊤`) / Repair | Cross-Tradition Signatures |
|---|---|---|---|---|
| **`P1` Observation & Closure** (`观与盲`) | Concealing intent, feints, active elicitation probes, and principal-agent sanction blindness | `FiberSplit` deception blindness; delegated handle inversion (`二柄`); mirror-steering capture despite `AirGapCut` | High-effort separating signals; active `捭阖` / `去好去惡` probing; grounded residual channels | *Sunzi* `詭道` & `知彼知己`; *Guiguzi* `捭阖`; *Han Feizi* `二柄`/`去好去惡`; Bayesian signaling |
| **`P2` Persistence & Dissipation** (`存与耗`) | Asymmetric attrition, reserve drain, irreversible floors, OODA tempo races, and culminating points | Uniform thin defense (`無所不備則無所不寡`); premature decisive clash (`速胜论`); Pyrrhic victory drain (`數勝…以亡`); overextension past culminating point | Local concentration (`集中优势兵力`); 3-stage protracted reversal; `CutAt` tempo preemption; sunsettable bounded struggle | Mao 《论持久战》; *Sunzi* `虛實`/`先勝後戰`; *Wuzi* `數勝`; Clausewitz culminating point; Blotto & OODA |
| **`P3` Gluing & Anti-Scalarity** (`合与阻`) | Multi-party coalitions, blocking cores, bilateral bribery splits, and middle-force alignment | Multi-front simultaneous hostility; 3-party empty-core cyclic betrayal; friend–enemy binary flattening | `Hezong` blocking coalition; United Front principal-enemy isolation & middle-force neutralization (`争取中间势力`) | *Zhanguoce* `合纵连横`; Mao 统一战线; *Arthaśāstra* `maṇḍala`; Cooperative core theory |
| **`P4` Diagonal & Unfolding** (`展与开`) | Regime shifts, non-stationary practice loops, and victor self-capture vs open post-victory correction | Permanent emergency exception (`军容入国` / Schmitt) locking victor into `Modal.Closed` / `Gfp` self-blind basin | `有理有利有节` bounded victory; `实践→认识→再实践` error loop; `OPEN_LOCUS` / constitutional checks | Mao 《实践论》&《矛盾论》; *Simafa* `軍容入國`; *Han Feizi* `五蠹`; Machiavelli mixed checks |
| **`验 ⊭` Model–World Boundary** | Finite winning streaks or historical analogies vs real-world non-stationarity & friction | Mistaking past tactical success or finite logs for eternal invincibility (`NEVER_CERTIFIED_BY_FINITE_LOGS`) | Pre-registered falsifiers, active stress probes, Clausewitzian friction & *Han Feizi* `參驗` discipline | `FinitePrefixFirewall`; *Han Feizi* `無參驗而必之者，愚也`; Clausewitz *Friktion*; Mao 《实践论》 |
| **`独 ⊭` Is–Ought Boundary** | Strategic dominance, survival rates, or game equilibria vs normative standing (`生生`) | Smuggling "victor is right" (Melian `δίκαια`, Social Darwinism, or Schmittian exception) out of bare mechanics | Keeping normative orientation (`有理`, `向〔生〕` in [`THEWAY.md`](../../../THEWAY.md)) openly outside dynamics | `EvaluativeIndependence` (`ParamIndep`); Thucydides V.89; Mao `有理` vs tactical mechanics |

---

## 2. Mao Zedong Thought (`毛泽东思想`) Mapped Precisely

In prior repository passes (`r-dynamics-physics-complexity`, `r-relational-self-and-datong`, `CROSSWALK`), Mao Zedong's strategic and dialectical corpus remained largely unmapped (with only copyright-restricted archival provenance in `sources/materialist-dialectics/PROVENANCE.json`). Here each core strand is decomposed into its formal dynamical claim (`理 ⊢`), empirical lab slice (`用 ▷`), and explicit epistemic/normative boundaries (`验 ⊭`, `独 ⊭`):

1. **《矛盾论》(*On Contradiction*, 1937) — Principal Contradiction, Aspect Flip & Antagonism Transition:**
   - **Dynamical structure (`P2`/`P3`):** In a coupled multi-factor conflict, identifying the *principal contradiction* corresponds to isolating the binding bottleneck constraint (`CutAt` / dominant drain edge). Within that contradiction, *aspect reversal* occurs strictly when cumulative net attrition crosses the balance threshold (`principal_aspect_flip_iff_net_attrition_gap` in `AsymmetricAttritionAndReversal.lean` and `H-SD2`). *Antagonistic vs. non-antagonistic transition* (`contradiction_antagonism_transition_iff`, `contradiction_two_way_regime_shift`) tracks whether shared viable coexistence (`joint reopening`, `positional_conflict_five_endgames_witness`) remains reachable or whether coercive commitment/zero-sum drain forces structural rupture.
   - **Boundary (`独 ⊭` & `验 ⊭`):** Real-world classification of which contradiction is "principal" or whether a conflict has crossed into antagonism is an empirical recognition (`Rule 2`), never self-certifying from finite observations, and dialectical reversal never by itself supplies moral warrant.
2. **《实践论》(*On Practice*, 1937) — Practice–Cognition–Re-Practice Loop:**
   - **Dynamical structure (`P1`/`P4`/`构 ⊤`):** Models subjective blueprint error as an ungrounded observation quotient (`FiberSplit`) that can only be broken by active intervention (`实践`) feeding residual error back into model revision (`再认识`).
   - **Boundary (`验 ⊭`):** Because the environment unfolds beyond any finite training prefix (`FinitePrefixFirewall`), the loop can refute flawed plans (`REFUTED`) or remain unrefuted on a finite prefix, never certifying permanent infallibility.
3. **《论持久战》(*On Protracted War*, 1938) & 《中国革命战争的战略问题》(*Problems of Strategy*, 1936):**
   - **3-Stage Asymmetric Reversal (`P2`):** When an initially weaker defender faces a stronger attacker whose logistics and internal cohesion drain over extended space-time, premature decisive clash (`速胜论`) hits an immediate Stage I ruin wall (`WALL_H2_premature_decisive_clash`), whereas capitulation (`亡国论`) forfeits recoverable slack. Preserving core reserve through Stage I (*Strategic Defense*), trading space for attrition to reach Stage II (*Strategic Stalemate*), and executing Stage III (*Strategic Counteroffensive*) only after crossing the net-attrition flip threshold resolves the asymmetry.
   - **Local Concentration (`集中优势兵力，各个歼灭敌人`, `P2`/`P3`):** Strategic interior lines combined with tactical exterior lines implement discrete Colonel Blotto concentration: even when total defender strength `18` is strictly less than total attacker strength `25`, concentrating superiority on isolated local fronts defeats uniform dispersal (`80/80` wins in `C2a_blotto_local_concentration`).
4. **统一战线 (*United Front*) & 有理、有利、有节 (*Reason, Advantage, Restraint*):**
   - **Coalition Geometry (`P3`):** Isolating the single principal adversary while winning over or neutralizing middle forces (`争取中间势力`) strictly dominates multi-front simultaneous hostility (`80/80` survival vs `80/80` collapse in `C1b_united_front_vs_multifront`).
   - **Bounded Victory (`P1`/`P2`/`P4` & `独 ⊭`):** `有利` (concrete viable margin) and `有节` (deliberate cessation, sunsettable emergency powers, and keeping external error channels open) map directly to `VictoryWithoutSelfCapture`, preventing the winner from locking into a self-blind `Modal.Closed`/`Gfp` dragon-slayer basin. Crucially, `有理` (*just grounds*) is **not** entailed by strategic efficiency—it sits on the normative side of `独 ⊭` (`EvaluativeIndependence`).

---

## 3. *Zhanguoce*, *Guiguzi*, Classical Chinese Strategy & Global Realism

| Tradition / Source | Core Strategic Concept | Formal Pillar & Mechanism | Existing / New Store Sayings (`r-sd1-strategic-struggle`) |
|---|---|---|---|
| ***Zhanguoce* (`《战国策》`)** | `合纵` (vertical balancing coalition) vs. `连横` (horizontal bilateral split & bribery) | `P3` coalition blocking threshold vs. asymmetric defection bribe threshold & 3-party empty-core cycle | `s-sd1-zhanguoce-hezong-lianheng` (`recalled`) |
| ***Guiguzi* (`《鬼谷子》`)** | `捭阖` (opening/closing elicitation) & `反应` | `P1` active epistemic probe breaking adversary concealment vs. `MirrorSteeringCapture` | `s-sd1-guiguzi-baihe` (`recalled`) |
| ***Sunzi* (`《孫子兵法》`)** | `全勝`, `詭道`, `以正合以奇勝`, `我專為一` vs `無所不備`, `避實擊虛`, `投之亡地`, `非利不動`/`亡國不可復存` | `P1` `FiberSplit` deception; `P2`/`P3` Blotto concentration; `P1`/`构 ⊤` Schelling commitment; `P2` irreversible cost floor | Stored verbatim in `BI1-S-SZ.txt` (`s-chinese-sunzi-*` cited + 9 new `s-sd1-sunzi-*`) |
| ***Wuzi* (`《吳子》`) & *Simafa* (`《司馬法》`)** | `數勝得天下者稀，以亡者眾`; `好戰必亡，忘戰必危`; `軍容入國則民德廢` | `P2` Pyrrhic attrition drain; two-sided war/complacency wall; `P1`/`P4` emergency exception self-capture | Stored verbatim in `BI1-S-WZ.txt`, `BI1-S-SM.txt` (`s-sd1-wuzi-*`, `s-sd1-simafa-*`) |
| ***Han Feizi* (`《韓非子》`)** | `二柄` (sanction-handle capture), `去好去惡` (anti-sycophancy), `論世為備` (non-stationary adaptation), `無參驗而必之者，愚也` | `P1` principal-agent delegation flip & blind-probe defense; `P4` regime adaptation; `验 ⊭` verification humility | Stored verbatim in `FA1-S-H07/49/50.txt` (`s-sd1-hanfei-*`) |
| ***Arthaśāstra*** | `maṇḍala` (neighbor = enemy, neighbor's neighbor = ally), `ṣāḍguṇya` | `P3` spatial graph coalition alignment & relative-gain switching | Cited: `s-indian-kautilya-fishes`, `-neighbour`, `-ally` |
| **Thucydides** | Melian Dialogue (`V.89–105`) power asymmetry vs. common protection; Corcyra *stasis* (`III.82–83`) semantic inversion | `独 ⊭` (power parity vs justice claim); `P1` semantic capture of evaluative terms under faction war | Cited: `s-greek-thucydides-melos-power`, `-faction` |
| **Machiavelli** | *Virtù* vs. *fortuna*; fox-and-lion; *Discourses* mixed institutional checks | `P2` reserve buffering against shocks; `P1` deception + force; `P4` anti-autocracy checks | `s-sd1-machiavelli-virtu-fortuna` (`recalled`) |
| **Clausewitz** | War as continuation of politics; *Friktion* / fog of war; culminating point of victory | `P2` bounded subordination to political end, stochastic drain, and overextension reversal | `s-sd1-clausewitz-politics-friction`, `-culminating-point` (`recalled`) |
| **Carl Schmitt** | Friend–enemy reduction & sovereign state of exception | **Formalized pathology (`P1`/`P4`):** permanent exception ratchets `Modal.Closed`/`Gfp` victor self-capture | Cited: `s-cx-econ-schmitt-friend-enemy-exception` |

---

## 4. Modern Strategic Game Theory & Formal Lean Bridges (`理 ⊢`)

Four zero-axiom (`Init`-only) Lean 4 modules inside [`ReflexiveEpistemicGame`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame.lean) (linked via [`strategic-struggle-coalition-and-asymmetric-games`](../results/records/strategic-struggle-coalition-and-asymmetric-games.md) and building directly on `Becoming.Kernel.Modal`, `Becoming.DeadlineCore`, `Becoming.EvaluativeIndependence`, `Becoming.FinitePrefixFirewall`, and `Becoming.OpenGames`) prove the core dynamics:

1. **Coalition & United Front (`CoalitionAndUnitedFront.lean`, `51` kernel theorem entries / `105` defs):**
   - Formalizes multi-party coalition strength, *Hezong* blocking threshold (`hezong_blocks_hegemon_iff`, `individual_vulnerability_vs_hezong`), *Lianheng* bribery defection threshold (`lianheng_bribe_breaks_coalition_iff`), coalition core stability (`coalition_core_nonempty_iff_no_blocking_pivot`), 3-party empty-core cyclic betrayal witness (`empty_core_cyclic_betrayal_witness`), United Front principal-enemy isolation & swing-force neutralization vs. multi-front failure (`principal_enemy_isolation_dominates_multi_front`, `swing_neutralization_strictly_improves_margin`, `united_front_isolation_concrete_witness`), and the `独 ⊭` boundary (`coalition_mechanics_param_indep`, `coalition_dominance_not_entails_orientation`, `coalition_evaluative_boundary_witness`) via `Becoming.EvaluativeIndependence`.
2. **Asymmetric Attrition, Blotto & Protracted Reversal (`AsymmetricAttritionAndReversal.lean`, `35` kernel theorem entries / `102` defs):**
   - Formalizes discrete Colonel Blotto local concentration vs. uniform defense thin-everywhere wall (`local_concentration_beats_uniform_defense`, `uniform_defense_thin_everywhere_wall`), 3-stage protracted war reversal & principal-aspect net-attrition flip vs. premature decisive clash wall (`principal_aspect_flip_iff_net_attrition_gap`, `protracted_reversal_three_stage_witness`, `premature_decisive_clash_loses_wall`), antagonistic ↔ non-antagonistic regime shifts (`contradiction_antagonism_transition_iff`, `contradiction_two_way_regime_shift`), and five positional conflict endgames (`positional_conflict_five_endgames_witness`: mutual ruin, deadlock, collapse, winner-take-all, joint reopening).
3. **Deception, Schelling Commitment & OODA Tempo (`DeceptionCommitmentAndDeterrence.lean`, `43` theorems / `68` defs):**
   - Formalizes incomplete-information feints exploiting `FiberSplit` vs. burdened separating verification signals (`feint_exploits_fiber_split`, `sunzi_guiguzi_feint_witness`, `deception_blocked_by_burdened_separating_signal`, `concrete_separating_signal_witness`), resolves the `s-cx-econ-schelling-commitment` tension by proving both **Schelling self-binding option removal strictly improving equilibrium payoff** (`schelling_option_removal_strictly_improves_equilibrium`) *and* the exact **bilateral brinkmanship mutual-ruin wall** (`overcommitment_brinkmanship_mutual_ruin_wall`), and establishes OODA tempo preemption via `Becoming.DeadlineCore.CutAt` (`tempo_asymmetry_preempts_slow_responder`, `ooda_tempo_preemption_witness`).
4. **Victory Without Self-Capture (`VictoryWithoutSelfCapture.lean`, `49` theorems / `100` defs):**
   - Formalizes the Dragon-Slayer Dilemma: totalizing victory and un-sunsetted emergency exceptions ratchet the victor into a self-blind `Modal.Closed` / `Modal.Gfp` capture basin (`totalizing_victory_locks_victor_into_closed_gfp`, `emergency_exception_ratchets_capture`), whereas bounded victory (sunsettable emergency powers + independent error channel) defeats the adversary while preserving open post-victory correction (`bounded_victory_preserves_viability_and_open_correction`, `dragon_slayer_contrast_witness`)—bounded on both sides by `验 ⊭` (`finite_winning_streak_cannot_certify_invincibility` via `Becoming.FinitePrefixFirewall`) and `独 ⊭` (`strategic_win_rate_not_entails_normative_good` via `Becoming.EvaluativeIndependence`).

---

## 5. Empirical Simulation Lab (`用 ▷`) & Honest Failure Walls

In [`experiments/strategic-struggle-dynamics-lab/`](../../../experiments/strategic-struggle-dynamics-lab/RESULTS.md) (pre-registered in [`PRE-REGISTRATION.md`](../../../experiments/strategic-struggle-dynamics-lab/PRE-REGISTRATION.md), frozen config SHA-256 `752ec03b1d4707b1244a0f9d1c1cec462b67eb9d64e6c3e5ee14cb82cf853fd5`, `sim.py` SHA-256 `04241190c74ed720b9da480665146dab75578262a0625d46980a8f0a4cbd7d3a`, `8/8` unit tests passing in `0.103s` under `-B -O -W error`), all **11/11 held-out criteria** (`N = 80` seeds `91001..91080`, disjoint from dev seeds `3101..3120`, all paired sign tests `p = 8.272e-25`) passed under `NEVER_CERTIFIED_BY_FINITE_LOGS`:

| Hypothesis Criterion | Arm A vs. Arm B / Condition | Measured Held-Out Outcome (`N = 80`) | Explicit Failure Wall / Rule 2 Limit |
|---|---|---|---|
| `C1a_hezong_vs_lianheng` | Hezong coalition vs. Lianheng bribery | `80/80` blocked vs. `0/80` | Coalition stability fails when split bribe exceeds pivot surplus |
| `C1b_united_front_vs_multifront` | United Front vs. multi-front war | `80/80` survive & isolate vs. `80/80` collapse | Fails if swing force refuses neutrality or principal misidentified |
| `C1c_wall_empty_core_cyclic` | 3-party cyclic betrayal regime | `80/80` unstable (mean `21.7375` betrayals / 24 rounds) | `WALL_H1_empty_core_cyclic_betrayal` (`ONLINE_REFUTED`) |
| `C2a_blotto_local_concentration` | Local concentration (`18` vs `25`) vs. uniform | `80/80` wins vs. `0/80` | Concentration fails if defender reserves exceed local burst |
| `C2b_protracted_reversal_and_wall` | 3-stage reversal vs. premature clash | `80/80` wins vs. `80/80` Stage I collapse | `WALL_H2_premature_decisive_clash` (`ONLINE_REFUTED`) |
| `C2c_transition_and_five_endgames` | Antagonism transitions & 5 endgames | `80/80` non-antagonistic kept, coercive rupture, reconciliation; `80/80` each endgame | Real transitions depend on unmodeled political agency |
| `C3a_feint_vs_separating_verification` | Unverified weak feint vs. burdened separating probe | Feint rate `0.9679` vs. `0.0` | Probe fails if verification burden exceeds defender reserve |
| `C3b_schelling_commitment_and_brinkmanship_wall` | Credible option removal vs. wide menu & bilateral brinkmanship | `80/80` higher (`8.7902` vs `3.4956`); bilateral ruin `0.9481` (`80/80`) | `WALL_H3_bilateral_brinkmanship` (`ONLINE_REFUTED`) |
| `C3c_ooda_tempo_preemption` | Fast OODA (`tau=1`) vs. matched slow | `80/80` dominant (mean `12.25` preemptions) vs. `0/80` | Speed advantage flips if fast loop skips error verification |
| `C4a_dragon_slayer_capture_vs_bounded_victory` | Totalizing victory vs. bounded victory | Totalizing `80/80` Phase 1 win, `>=0.90` pre-shock proxy, `80/80` post-shock collapse; bounded `0/80` collapse | Self-capture is invisible on pre-shock proxy (`验 ⊭`) |
| `C4b_wall_blitz_restraint` | Excessive initial restraint vs. rapid sunsettable defense under blitz | `80/80` opening-phase loss under excessive restraint vs. `0/80` | `WALL_BLITZ_RESTRAINT` (`ONLINE_REFUTED`): naive passivity loses to sudden blitz |

---

## 6. Two Boundaries That Never Yield (`验 ⊭` & `独 ⊭`)

1. **Empirical Humility (`验 ⊭` / `FinitePrefixFirewall`):** Neither a winning streak in game simulations nor historical patterns in *Zhanguoce*, *Sunzi*, or *On Protracted War* certifies eternal invincibility. Every real engagement faces Clausewitzian *Friktion*, *Han Feizi*'s non-stationary regime shifts (`論世之事`), and hidden capabilities outside finite probe prefixes (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
2. **Evaluative Independence (`独 ⊭` / `ParamIndep`):** Knowing *how* coalitions block, *how* Blotto concentration wins, *how* Schelling commitment shifts equilibria, or *how* bounded struggle avoids self-capture proves **nothing** about what ends ought to be pursued or which bearer has moral standing. Strategic mechanics are direction-neutral; keeping life and the future open (`向〔生〕` in [`THEWAY.md`](../../../THEWAY.md)) remains an explicit, unforced normative commitment outside every game theorem.
