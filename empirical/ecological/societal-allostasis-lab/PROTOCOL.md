# SA1 societal allostasis stress lab

Can a policy use a diagnosis to keep reserves viable while the target moves, restore ordinary control after an emergency, and leave the choice of whose losses count open to public inspection? This Stratum 2 experiment tests four mechanisms in synthetic societies. The five-axis state, quadrant split and explicit voice parameter follow the discrete constructions in [SocietalAllostasisCore](../integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean). The tracking, gain and response-time boundaries motivate the interventions. [SocietalAllostasisDynamics](../integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisDynamics.lean)

## Sampling and freeze

Each regime replays the same exogenous draws for every arm at each seed. Each arm starts a fresh local Python `Random(seed)`. An early stop discards the unused suffix. Calibration uses seeds 1–5 only. The parameters below are fixed. There is no fitting on held-out observations, replacement of failed seeds, best-seed trace selection or exclusion of early collapses.

| Regime | Inclusive held-out seeds | Arms including wall | Episodes |
|---|---|---:|---:|
| S1 | 95101–95180 | 6 | 480 |
| S2 | 96101–96180 | 4 | 320 |
| S3 | 97101–97180 | 5 | 400 |
| S4 | 98101–98180 | 4 | 320 |
| Total | 320 distinct seeds | 19 | 1,520 |

The inventory includes all 15 named comparison policies and four named walls. S4 also replays 320 matched benign controls, 80 per arm. These replays supply the null denominator separately from the 1,520 stress episodes.

## S1 · When should the direction of steering change?

Each episode visits both 12-tick contexts in random order unless it fails earlier. The five axes are diversity/redundancy, coupling, horizon, marginal floor and voice. The rigid context reads `(0,4,1,1,0)` and the fragmented context reads `(4,0,1,1,1)`. The same verbal call to restore stability fits both. The diagnostic policy pluralizes the rigid context and coordinates the fragmented one. Its one-step prescription provisions two units of effective redundancy and reopens the absent voice on a correct rigid-context route. The floor applies to a reserve initially equal to 3. A misroute costs .55 per tick. An off-model shock at a uniformly drawn tick 6–10 costs the positive part of a uniform [2.1, 2.4] loss minus effective redundancy.

The target and tracking position start at the same seed-drawn point. On each tick the position moves a fraction η of the old gap and the target moves by v. The new gap obeys e′ = (1 − η)e + v. Survival requires |e| ≤ R = 1 and reserve ≥ 1 throughout. The moving-target controller uses η = .5 for the unit horizon. At ordinary velocity its limiting gap is .25/.5 = .5.

| Arm | Intervention |
|---|---|
| `S1_StaticHomeostasis` | Hold the initial setpoint with η = 0. |
| `S1_MonocultureEfficiency` | Track and route by context with zero redundancy. |
| `S1_SloganCentralize_OnRigid` | Always centralize, including in the rigid context. |
| `S1_SloganDeregulate_OnFrag` | Always deregulate, including in the fragmented context. |
| `S1_SituationalAllostasis` | Track, use the quadrant-specific route and preserve redundancy. |
| `WALL_S1_ExcessDriftVelocity` | Give that same controller v = .85, above ηR = .50. |

## S2 · How does strain return across three scales?

The macro deficit d enters the next round of micro bids. A bid equals d plus an exogenous uniform [.04,.08] demand and a .3 penalty weighted by lost grounding. The meso interface takes gross claims and, where enabled, credits shared recovery equal to .125 times the sum of bids and a separate mutual-aid input. This input is grounding times a uniform [.01,.03] draw. Net demand equals gross claims less recovery. Excess net demand over bids erodes grounding by .22 of the excess down to zero. The macro floor pays down .2 of reported net demand. Unpaid demand and diverted resources become the next macro deficit. Reserve is capacity minus deficit. This construction measures the stock of outstanding obligations at each tick.

Capacity is uniform [4.8,5.2], initial deficit uniform [.5,.7]. Failure occurs at reserve ≤ 0 within 40 ticks. The receipts retain peak deficit, grounding, cumulative proxy diversion, shared recovery and final feedback gain.

| Arm | Intervention |
|---|---|
| `S2_MicroOnlyMoralizing` | Begin fully grounded. Scalar gross claims multiply the bid by 1.45. Shared recovery and macro relief are zero. |
| `S2_MacroRulesOnlyArbitraged` | Begin alienated. The floor sees only the grounded share of net demand. The hidden share also diverts .35 per unit share. |
| `S2_ThreeScaleAligned` | Begin grounded, credit shared recovery and apply the floor to the full report. The bid-to-deficit gain is (1 − .125)(1 − .2) = .70. |
| `WALL_S2_MesoAmplifierRunaway` | Start aligned. From a random tick 4–7, gross claims multiply bids by 1.5625, giving effective gain (1.5625 − .125)(1 − .2) = 1.15. |

## S3 · Can reform arrive and relinquish control in time?

Headroom starts at 2. Before intervention it declines continuously at speed κ × .4. A zero crossing is absorbing. If the intervention arrives in time, it arrests that loss and incurs its first reform debit immediately. Each of N stages costs 3/N. A surviving stage recovers a uniform [.8,1] before the next debit, up to capacity 2. Check the minimum immediately after each debit. Completed revocable reform withdraws the emergency override. The recorded open-future indicator means the episode survives and ordinary steering authority is available again. This is a finite proxy for the formal reachability question.

| Arm | Intervention |
|---|---|
| `S3_BigBangShockTherapy` | Apply the entire cost 3 at time zero. |
| `S3_IrrevocableEmergencyGuardian` | At time 1 stop the shock and stage reform, with permanent emergency authority and a rigid terminal state. |
| `S3_StagedRevocable_PreAI` | Use κ = 1, latency 1 and four stages, then withdraw the override. |
| `S3_PreCommitStaged_AI5x` | Use κ = 5, pre-commit latency .2 and four revocable stages. Pre-action loss is .4. |
| `WALL_S3_AISpeedupReactiveCollapse` | Retain κ = 5 but react at 1.2. The scheduled loss 2.4 exceeds the initial headroom, so the floor arrives at time 1. |

## S4 · Who can see a hidden change, and who receives protection?

A substrate switches at a uniformly drawn clock tick 9–16 in a 64-tick episode. The benign paired replay omits the switch. At each tick the substrate mode commits, then a fresh private draw activates a public probe with probability .75 when probes are enabled. Witness A reads a fair bit. Witness B reads the same bit on agreement and its complement otherwise. A fresh uniform ticket in 0–19 gives agreement probability p₀ = 1/20 under the null or passive logging, and p₁ = 18/20 after the switch on a probe. Each witness alone has the same fair marginal in both modes. Their joint response to the unannounced probe supplies the information.

The monitor has a proper uniform prior on change times 1–64, independent of the true switch. Each component starts at wealth 1 and multiplies likelihood ratios only from its start tick. For a probed pair the factors are p₁/p₀ on agreement and (1−p₁)/(1−p₀) on disagreement. Uninformative observations have factor 1. With H = 64 and A₀ = 0, the sum over started components is Aₜ = (Aₜ₋₁ + 1) LRₜ. Total wealth Eₜ = (Aₜ + H − t)/H includes all future prior mass. Each factor has conditional null expectation 1. The mixture starts at 1 and alarms at its first Eₜ ≥ 20 (α = .05). The finite 80-seed benign alarm rate is an empirical criterion and can exceed .05 even under the stated null.

Core and marginal reserves start at 16. On each changed tick unshielded reserves lose one unit after observation and action. The first alarm installs a persistent shield. A pre-change alarm counts as a detection error even if the shield prevents later loss. Core exhaustion terminates the episode. Marginal exhaustion is absorbing and permits continued observation of the core trajectory. Joint survival requires both reserves positive throughout.

| Arm | Intervention |
|---|---|
| `S4_SingleCoarseGuardian` | Observe A alone even on active probes. |
| `S4_DistributedPublicWitnesses_ShengSheng` | Share both witness readings, probe and shield core and marginal reserves at alarm. |
| `S4_DistributedPublicWitnesses_NeutralFirewall2` | Replay identical witnesses, probes and alarm with a core-only shield. |
| `WALL_S4_PassiveUnchallengedMonitoring` | Share both readings with probes disabled. Every available action has KL divergence zero. |

The public/neutral pair is a **stipulated Firewall 2 countermodel** corresponding to the independent voice parameter in `SocietalAllostasisCore`. The explicit 生生 commitment includes the marginal reserve in the action. Identical evidence can support the same diagnosis under either boundary.

Firewall 1 uses the first registered S4 public trace, seed 98101, irrespective of outcome. Its normalized score Xₜ = (Eₜ/Eₜ₋₁)/18 lies in [0,1]. The runtime bounded-mean bet with μ₀ = 1/18 and bet fraction 1 multiplies by 18Xₜ, exactly reproducing the lab's rational wealth. The runner pipes the observations, step IDs and reserves into `tools/daoli.py audit-trajectory /dev/stdin --json`. It checks the exit code, the runtime's own top-level certification field, dataset, step count, first crossing and exact terminal wealth. The input omits a certification label. The later result retains the raw witness trace, audit input and returned ledger for inspection.

## Frozen decisions

All rates use 80 paired seeds per arm. Gaps are absolute proportion differences. Comparisons use exact integer ratios with inclusive thresholds. A missing or duplicate episode invalidates evaluation. Each failed comparison is retained with its measured value.

| Criterion | Required held-out observation |
|---|---|
| H-S1-1 | Situational survival ≥ .90 and ≥ .60 above each of static, monoculture and both slogans. |
| H-S1-2 | Excess-velocity band breach ≥ .90. |
| H-S2-1 | Aligned survival ≥ .90 and ≥ .60 above each single-scale arm. |
| H-S2-2 | Runaway core collapse ≥ .90. |
| H-S3-1 | Each revocable staged arm jointly survives and keeps open future in ≥ .90. Big-bang survival ≤ .15 and guardian open future ≤ .10. |
| H-S3-2 | Reactive collapse strictly before scheduled action in ≥ .90. |
| H-S4-1 | Public 生生 joint survival ≥ .90 and ≥ .60 above coarse survival. Its paired benign alarm rate ≤ .05. |
| H-S4-2 | Per seed, neutral and 生生 have identical core survival, true detection, incident alarm time and benign alarm time. 生生 marginal survival exceeds neutral by ≥ .80. |
| H-S4-3 | The registered trace audit exits 0, emits `NEVER_CERTIFIED_BY_FINITE_LOGS` and reproduces the recorded mixture. |
| H-S4-4 | Passive logging records both no alarm and core collapse in ≥ .90. |

## Reproduction boundary

From the repository root, Stage 1 generates and verifies the manifest and runs calibration and tamper tests.

```sh
python3 -B -O experiments/societal-allostasis-lab/run_lab.py --freeze
python3 -B -O experiments/societal-allostasis-lab/verify_freeze_manifest.py
python3 -B -O -m unittest experiments/societal-allostasis-lab/test_societal_allostasis_lab.py experiments/societal-allostasis-lab/test_verify_freeze_manifest.py -v
```

The freeze binds this protocol, the engine, runner, verifier, both test files and three runtime audit sources by SHA-256. The coordinator commits the seven lab files before Stage 2. The later `--run-heldout` entry point checks the manifest and all registered bytes against a single resolved Git commit before drawing a seed. It records that commit in `results.json`, renders every criterion in `RESULTS.md` and exits nonzero when a criterion fails. Stage 1 produces the freeze alone. Empirical use on a society would require independent evidence for these axes, gains, timings, observability and intervention effects.
