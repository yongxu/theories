#!/usr/bin/env python3
"""Hardened `-B -O`-safe verifier for `Item12ScopePhaseBoundary` (Row `IT12` / `IT12C` / `IT12E` / `IT12G` / `IT12H` / `IT12I`: 3 L1 0-axiom + 16 L2 Mathlib + root).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, preserving newlines).
2. Forbidden-token & multi-line import scanner:
   - L1 modules (`EndogenousCouplingEvolution`, `OverlappingGenerationsCrux`, `CruxAndInvarianceDissection`): forbids `sorry`, `admit`,
     `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `skipKernelTC`, `opaque`, `partial`,
     `lemma`, `private`, `class`, `instance`, `#eval`, `#reduce`, `#exit`, `funext`, `by_cases`,
     `Classical.*`, plus `Mathlib`, `UniversalKernel`, `QuantumOperatorLayer`, and retired M5 compat shells
     (`ObservationalFidelity`, `FiniteProbKrylov`, `PassThrough`, `LayerJoins`).
   - L2 + root (`StochasticOrderThreshold`, `Item12ScopePhaseBoundary`): forbids the same escape tokens
     (allowing Mathlib `Classical.`/`by_cases`/`funext` in L2 Proofs) and forbids `UniversalKernel`,
     `QuantumOperatorLayer`, and retired M5 compat shells.
3. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` (`-DwarningAsError=true`,
   0 errors, 0 warnings) using strict single-threaded env (`LEAN_NUM_THREADS=1`,
   `BECOMING_LEAN_SLOTS=1`, `BECOMING_JOBS=1`).
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`, **transitive**
   `env.header.moduleData` DFS traversal, `Lean.isExtern`, `Lean.Compiler.getImplementedBy?`,
   `isUnsafe`, and non-source-ranged compiler-helper checks (`allowed_authored = []` on L1,
   `STANDARD_AXIOMS` on L2 + root).
5. Anti-drift Gate 2/3a/3b/3c/4 compliance, Python `-B -O` hygiene (no bare `assert`, no literal
   home paths), `--with-tampers` (default on unless `--skip-tampers`), `--static-only`
   (`EXACT_LEAN=0`, scanning `.lean` files cleanly individually or together), and `--check-only`
   without overwriting `utc`.

Limitations & Failure Walls: static scans and kernel-axiom checks verify formal syntactic/kernel
compliance only and never establish empirical model correspondence (Rule 2), eternal safety from
finite passing prefixes (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), immunity under `WALL_IT12_1` /
`WALL_IT12_2` / `WALL_IT12_3`, or normative choices (`独 ⊭`).
"""
from __future__ import annotations

import argparse
import ast
import contextlib
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
REPO_ROOT = LEAN_ROOT.parents[4]
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
HOME_PATH_NEEDLE = "/" + "Users" + "/"

STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})

COMMON_FORBIDDEN_TOKENS = (
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"@\[[^\]]*\bimplemented_by\b",
    r"@\[[^\]]*\bextern\b",
    r"\bnative_decide\b",
    r"skipKernelTC",
    r"\bopaque\b",
    r"\bpartial\b",
    r"\blemma\b",
    r"\bprivate\b",
    r"\bclass\b",
    r"\binstance\b",
    r"#eval\b",
    r"#reduce\b",
    r"#exit\b",
)
L1_FORBIDDEN_TOKENS = COMMON_FORBIDDEN_TOKENS + (
    r"\bfunext\b",
    r"\bby_cases\b",
    r"\bClassical\.",
)

RETIRED_M5_SHELLS = (
    "ObservationalFidelity",
    "FiniteProbKrylov",
    "PassThrough",
    "LayerJoins",
)
CORE_FORBIDDEN_IMPORTS = ("Mathlib", "QuantumOperatorLayer", "UniversalKernel") + RETIRED_M5_SHELLS
PHASE_FORBIDDEN_IMPORTS = ("QuantumOperatorLayer", "UniversalKernel") + RETIRED_M5_SHELLS

MARKET_WORDS = frozenset({
    "cost", "costs", "costly", "costing", "charge", "charges", "charged", "charging",
    "budget", "budgets", "budgeted", "price", "prices", "priced", "pricing",
    "market", "markets", "profit", "profits", "profitable", "revenue", "tax", "taxes",
    "money", "dollar", "dollars", "pay", "pays", "paid", "paying", "payment", "payments",
    "spend", "spends", "spending", "spent", "accounting", "credit", "credits", "credited",
    "crediting", "fee", "fees", "fund", "funds", "funded", "funding",
})

FORBIDDEN_REDEF_NAMES = frozenset({"FiberSplit", "ParamIndep"})

SCOPE = (
    "Formal Theory (`理 ⊢`) Lean 4 verification of `Item12ScopePhaseBoundary` (`Row IT12` / `IT12C` / `IT12E` / `IT12G` / `IT12H` / `IT12I`) "
    "across three zero-axiom Init-only L1 modules (`EndogenousCouplingEvolution`, "
    "`OverlappingGenerationsCrux`, and `CruxAndInvarianceDissection`), sixteen standard-Mathlib L2 modules "
    "(`StochasticOrderThreshold`, `ContinuousCouplingNetwork`, `StochasticMultiAgentPercolation`, "
    "`ContinuousOneWayFirewall`, `ContinuousSelfConcernGenesis`, `ContinuousNonBinaryCourseMenus`, "
    "`ContinuousStochasticNucleation`, `ContinuousVolterraOpenCarriers`, `CoordinateFreeSpectralBlanket`, "
    "`MicroscopicMarkovNucleation`, `CheegerAndPlasticityBifurcation`, `ContinuousTimeVolterraAndBranching`, "
    "`FirstPrinciplesToKernelBridge`, `NonEquilibriumFlowAndQuasipotential`, "
    "`ContinuousStateLangevinAndNonConvexSGD`, and `DynamicGraphSpectralEmergence`), "
    "and root barrel (`Item12ScopePhaseBoundary.lean`). Formalizes co-evolving coupling-graph "
    "persistence with the decoupling wall-building trap (`c_sever < c_sustain`, `WALL_IT12_1`), "
    "assortative reciprocal lock threshold (`Modal.Closed`/`Modal.Gfp`), and lag hysteresis; KL-DPI / "
    "Le Cam sub-threshold confusion wall (`T_headroom * Δ`, `WALL_IT12_2`) vs constructive SPRT "
    "log-likelihood updater switching to `Weighting.IncreasingInOwn` (`<= δ` error); OLG transitive "
    "scope lift past own finite lifespan vs terminal-generation cutoff (`WALL_IT12_3`) plus `07 §4.7` "
    "Crux biconditional; `07 §4.6` `P2`/`P4` effect-closure dissection, four structural `07 §4.7` "
    "Crux obstructions, `07 §4.2` Step-of-Invariance reduction to non-privileged `de dicto` positionality, "
    "and finite non-binary multi-level course menus; continuous-time `Fin n` coupling-weight & reserve "
    "co-evolution joining `OperationalSpace` (`ContinuousDissipative`/`Willems`) and "
    "`ContinuousFourWallCone`; multi-agent `Fin n` reciprocal-cluster percolation expansion vs "
    "sub-threshold KL-DPI/Pinsker and adaptive Wald–Chernoff fragmentation bounds; continuous-stochastic "
    "exclusion of zero-return `U_oneWay`; universal continuous gradient & replicator genesis of "
    "`Weighting.IncreasingInOwn` vs `WALL_G1..G3` (proxy overpowering, steep discount blindness, zero-return "
    "one-way invariant); continuous compact-interval `[0, M]^N` N-player course menus (unique Nash, "
    "widening reserve/payoff drop, two-threshold continuous reciprocal gate `(N-1)R/(2N) <= κ` local vs "
    "`(2N-1)R/(2N) < κ` global unique, uncoupled non-interference converse); `d`-dimensional CNT spatial "
    "stochastic nucleation inside two-sided living noise window `(ε_min, ε_max)` with semipermeable membrane "
    "tension reduction vs frozen-`同` / chaos-`乱` / mean-field exposure collapse; non-Markovian Volterra "
    "delayed-echo collapse and finite-window `FiberSplit` impossibility vs exponential-kernel safe window "
    "`W*` plus open-carrier birth/split/merge mass conservation vs split-dilution floor collapse; "
    "coordinate-free `Equiv.Perm V`-invariant spectral conductance, Markov-step leakage, centered-mode "
    "Rayleigh bounds vs uniform-expander thermal dispersion impossibility; microscopic reversible Metropolis "
    "Markov chain on `Fin (N + 1)` deriving closed-form Poisson hitting times and Freidlin–Wentzell "
    "Arrhenius bounds plus metastable living temperature window; full two-sided discrete Cheeger inequality "
    "`(1/2) φ_W^2 <= λ₂ <= 2 φ_W`, lazy Markov `t`-step variance contraction/trapping, and endogenous "
    "Hebbian plasticity symmetry-breaking vs thermal homogenization wall; `MeasureTheory.intervalIntegral` "
    "continuous-time Volterra power-law collapse vs exponential-kernel `W*_cont` and Galton–Watson "
    "branching proliferation vs renewal-gated floor preservation; `L2 -> L1` Core Kernel bridges "
    "(spectral `obsB` -> `Modal.Closed`/`FiberSplit`, continuous Volterra `W*_cont` -> `Modal.Gfp`/viability, "
    "microscopic nucleation -> `ClosedCapture` escape); finite-state non-equilibrium steady-state flux "
    "decomposition, Fill reversibilization, Schnakenberg entropy production & exact discrete TUR, directed "
    "shortest-action quasipotentials, and heterogeneous `Fin 3` cycle spectral acceleration over `A`; "
    "continuous-state `Fin d -> ℝ` discrete Onsager–Machlup / Gaussian Girsanov path ratios, non-convex "
    "descent & PL noise-ball contraction, strict saddle escape, multi-channel log-barrier `VetoGuardedOrder` "
    "viability, Edge-of-Stability overshoot wall (`WALL_LANGEVIN_EOS`), and living temperature window; and "
    "`Equiv.Perm ℕ`-invariant `OpenCouplingGraph` operators (`birth`, `split`, `merge` Dirichlet/Rayleigh "
    "pullback contraction, `plasticityStep`), budding blanket strengthening, supercritical over-splitting "
    "& weak-sibling dissociation (`WALL_DYN_OVERSPLIT`), and 2-blanket kernel bridge, preserving `独 ⊭` "
    "(`EvaluativeIndependence.Independent` / `ParamIndep.cannot_entail`) and `验 ⊭` (`FinitePrefixFirewall`). "
    "Limitations & failure walls: theorems hold only inside explicit discrete/continuous/stochastic/microscopic "
    "models and never establish Rule 2 empirical correspondence; finite passing traces never certify "
    "eternal viability (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`); failure walls hold under cheap severing "
    "(`WALL_IT12_1`), sub-threshold headroom (`WALL_IT12_2`), terminal cutoff (`WALL_IT12_3`), bounded-drift "
    "hysteresis barriers, genesis failure walls (`WALL_G1..G3`), frozen/chaos/mean-field nucleation walls, "
    "Edge-of-Stability step overshoot (`WALL_LANGEVIN_EOS`), unbounded/power-law Volterra memory & ungated "
    "branching/over-splitting (`WALL_DYN_OVERSPLIT`), uniform-expander / thermal homogenization mixing, "
    "`FiberSplit` positive conductance, and `ClosedCapture` unread/frozen lock; and dynamics never entail "
    "ethical choices toward `U_oneWay` (`独 ⊭`)."
)

COMPILER_SUFFIXES = (
    ".mk.injEq",
    ".injEq",
    ".inj",
    ".noConfusion",
    ".noConfusionType",
    ".casesOn",
    ".recOn",
    ".rec",
    ".ctorIdx",
    ".toCtorIdx",
    ".sizeOf_spec",
    ".below",
    ".brecOn",
    ".binductionOn",
    ".eq_1",
    ".eq_2",
    ".eq_3",
    ".eq_4",
    ".eq_5",
    ".eq_6",
    ".eq_7",
    ".eq_8",
    ".eq_def",
)
INTERNAL_SPLITTER_MARKERS = ("._match_", ".match_", "._proof_", "._simp_", ".eq_def", ".eq_")

MODULE_SPECS = [
    {
        "mod": "Item12ScopePhaseBoundary.EndogenousCouplingEvolution",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/EndogenousCouplingEvolution.lean",
        "layer": "L1",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.lt_sub_of_add_lt",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.cond_false_zero",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.cond_true_val",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.evoEq_true_iff",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.evoCoreScope_iff",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.evoWideScope_iff",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.trapChoice_sever_beats_keep",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.coupledTrapFormation_recip",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.severedTrapFormation_recip",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.severedTrapFormation_ext_zero_return",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.severedTrapFormation_oneWay_zero_return",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.endogenous_decoupling_wall_building_trap",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.wall_building_trap_witness",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.net_threshold_sustain_beats_sever",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.net_wide_lock_modal_gfp",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.net_reciprocation_spread_one_step",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.wideLockedFormation_recip",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.coreOnlyFormation_recip",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.endogenous_reciprocation_spread_and_lock_threshold",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.evoRecipNetwork_assortativeClosed",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.reciprocation_spread_witness",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.hyst_wide_equilibrium_closed",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.hyst_contracted_step_stays_false",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.hysteresis_irreversible_contraction_wall",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.hysteresis_lock_in_witness",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.evoTracePrefix_agree_before",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.coupling_evolution_prefix_separation",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.evoDropOneWay_increasingInOwn",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.evoCareOneWay_increasingInOwn",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.evo_oneWay_identical_survivors",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.coupling_evolution_parametric_independence",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.coupling_evolution_unrestricted_unentailed",
            "Item12ScopePhaseBoundary.EndogenousCouplingEvolution.coupling_evolution_boundary_separations",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary.StochasticOrderThreshold",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/StochasticOrderThreshold.lean",
        "layer": "L2",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.push_bool_true_add_false",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.kl_dpi_pinsker_error_floor",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.kl_dpi_order_formation_error_lower_bound",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.expectedStop_le_horizon",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.adaptive_seq_order_formation_error_lower_bound",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.runSprtUpdater_llr",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.runSprtUpdater_switched_iff_crossed",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.exp_llrState_eq_bernoulliEProcess",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.sprt_typeI_false_switch_bound",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.bhattCoeff_pos",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.bhattCoeff_lt_one",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.bhattSep_pos",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.exp_neg_half_llrStep",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.weighted_root_ratio_local",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.revChernoffWealth_isNonnegSupermartingale",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.treeExp_le_of_length",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.sprt_typeII_missed_switch_bound",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.reserve_headroom_survives_before_breach",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.stochastic_sprt_self_concern_emergence",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.exoTwoStepPrior_isFullSupportPrior",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.endoTwoStepLaw58_isSimplexDist",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.endoTwoStepLaw58_klDiv_le_half",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.subthreshold_noise_wall_witness",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.superThresholdWitness_holds",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.clearingCareDweller_increasingInOwn",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.clearingCareDweller_prefers_dweller",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.stochastic_prefix_noncertification",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.stochastic_dynamics_evaluative_independence",
            "Item12ScopePhaseBoundary.StochasticOrderThreshold.stochastic_threshold_boundary_separations",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary.OverlappingGenerationsCrux",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/OverlappingGenerationsCrux.lean",
        "layer": "L1",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.natSubSelf",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.ltPredOfSuccLt",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.subLtSubRightOfLe",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.fourAddSubTwo",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.reachesAlong_prepend",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.reachesAlong_to_withinClosure",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.reachesAlong_converse_iff_withinClosure",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.allHandoffsBelow_true_iff",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.reaches_olg_of_all",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.all_of_reaches_olg",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.olgScope_iff_reaches",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.mem_genRange_iff",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.olg_late_viability_depends_on_successor",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.olgFormation_orbit_one",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.olgFormation_reciprocally_coupled",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.olgRenew_ge_two_of_active",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.olg_transitive_scope_lifts_past_own_end",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.no_reach_past_terminal",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.olgScope_false_past_terminal",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.olgFormation_zero_return_outside",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.terminal_generation_cutoff_wall",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.crux_iff_stepOfInvariance_at_standpoint",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.olg_crux_biconditional",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.clearing_and_olg_crux_biconditional",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.olgDropPostTerminal_increasingInOwn",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.olgCountPostTerminal_increasingInOwn",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.olg_dynamically_identical_survivors_opposite_post_terminal_stance",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.olg_crux_two_sided_independence",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.crux_all_effects_iff_step_of_invariance",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.olgPrefix_agree_before",
            "Item12ScopePhaseBoundary.OverlappingGenerationsCrux.olg_crux_finite_prefix_wall",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary.ContinuousCouplingNetwork",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/ContinuousCouplingNetwork.lean",
        "layer": "L2",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.ContinuousCouplingNetwork.weightedDeficit_nonpos_of_viable",
            "Item12ScopePhaseBoundary.ContinuousCouplingNetwork.network_weighted_storage_antitone",
            "Item12ScopePhaseBoundary.ContinuousCouplingNetwork.network_gronwall_tube",
            "Item12ScopePhaseBoundary.ContinuousCouplingNetwork.network_four_wall_certifies_kernel",
            "Item12ScopePhaseBoundary.ContinuousCouplingNetwork.continuous_wall_it12_1_decoupling_trap",
            "Item12ScopePhaseBoundary.ContinuousCouplingNetwork.continuous_trap_severs_reachesAlong",
            "Item12ScopePhaseBoundary.ContinuousCouplingNetwork.continuous_trap_witness",
            "Item12ScopePhaseBoundary.ContinuousCouplingNetwork.continuous_reciprocal_absorption_tube",
            "Item12ScopePhaseBoundary.ContinuousCouplingNetwork.absorption_sublevel_modal_closed",
            "Item12ScopePhaseBoundary.ContinuousCouplingNetwork.continuous_absorption_witness",
            "Item12ScopePhaseBoundary.ContinuousCouplingNetwork.continuous_hysteresis_irreversibility",
            "Item12ScopePhaseBoundary.ContinuousCouplingNetwork.continuous_hysteresis_witness",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary.StochasticMultiAgentPercolation",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/StochasticMultiAgentPercolation.lean",
        "layer": "L2",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.StochasticMultiAgentPercolation.multi_agent_percolation_expansion_threshold",
            "Item12ScopePhaseBoundary.StochasticMultiAgentPercolation.subthreshold_percolation_fragmentation_bound",
            "Item12ScopePhaseBoundary.StochasticMultiAgentPercolation.coarse_channel_percolation_fragmentation_bound",
            "Item12ScopePhaseBoundary.StochasticMultiAgentPercolation.multi_agent_adaptive_percolation_barrier",
            "Item12ScopePhaseBoundary.StochasticMultiAgentPercolation.fin3Eq_true_iff",
            "Item12ScopePhaseBoundary.StochasticMultiAgentPercolation.fin3AllScope_iff",
            "Item12ScopePhaseBoundary.StochasticMultiAgentPercolation.fin3ClusterFormation_recip",
            "Item12ScopePhaseBoundary.StochasticMultiAgentPercolation.percolation_expansion_witness",
            "Item12ScopePhaseBoundary.StochasticMultiAgentPercolation.subthreshold_fragmentation_witness",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary.ContinuousOneWayFirewall",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/ContinuousOneWayFirewall.lean",
        "layer": "L2",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.ContinuousOneWayFirewall.zeroCausalReturn_no_reachesAlong",
            "Item12ScopePhaseBoundary.ContinuousOneWayFirewall.continuous_oneWay_outside_endogenous_scope",
            "Item12ScopePhaseBoundary.ContinuousOneWayFirewall.fin4Eq_true_iff",
            "Item12ScopePhaseBoundary.ContinuousOneWayFirewall.fin4CoreScope_iff",
            "Item12ScopePhaseBoundary.ContinuousOneWayFirewall.fin4Formation_recip",
            "Item12ScopePhaseBoundary.ContinuousOneWayFirewall.fin4OneWay_zeroReturn",
            "Item12ScopePhaseBoundary.ContinuousOneWayFirewall.fin4OneWayNet_holds",
            "Item12ScopePhaseBoundary.ContinuousOneWayFirewall.fin4DropOneWay_increasingInOwn",
            "Item12ScopePhaseBoundary.ContinuousOneWayFirewall.fin4CareOneWay_increasingInOwn",
            "Item12ScopePhaseBoundary.ContinuousOneWayFirewall.fin4_oneWay_identical_survivors",
            "Item12ScopePhaseBoundary.ContinuousOneWayFirewall.continuous_oneWay_evaluative_independence",
            "Item12ScopePhaseBoundary.ContinuousOneWayFirewall.continuous_oneWay_unrestricted_unentailed",
            "Item12ScopePhaseBoundary.ContinuousOneWayFirewall.csTracePrefix_agree_before",
            "Item12ScopePhaseBoundary.ContinuousOneWayFirewall.continuous_oneWay_prefix_noncertification",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary.CruxAndInvarianceDissection",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/CruxAndInvarianceDissection.lean",
        "layer": "L1",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.effectClosed_carries_downstream",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.effectClosed_satisfies_p2_split",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.wakeRel_dec_all",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.allEffectsPred_closed",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.p2_p4_three_way_separation_witness",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.actual_effect_scope_blind_to_foreclosed_loss",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.ownLine_and_separateBearer_agree_on_joint_widening",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.conflated_bearer_permits_sacrifice_separate_blocks",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.foreseen_scope_rewards_willful_blindness",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.reasonable_foresight_beats_blind_sensor",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.reasonable_foresight_fails_p4_beyond_inquiry",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.nonPrivileged_deDicto_forces_boundaryInvariant",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.nonPrivileged_deDicto_forces_unrestricted",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.deSe_indexical_refutes_step_of_invariance",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.privileged_boundary_refutes_step_of_invariance",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.step_of_invariance_exact_reduction_and_nonentailment",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.mem_levelList_iff",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.menuLe_true_iff",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.menuLe_widensOn",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.discretePoolVal_strict_mono_in_first",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.discrete_menu_unique_nash_at_cap",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.nonBinary_menu_widening_shifts_nash_and_drops_continuation",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.natSub_lt_of_lt_add",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.nonBinary_reciprocal_gate_restores_viable_nash",
            "Item12ScopePhaseBoundary.CruxAndInvarianceDissection.nonBinary_four_level_menu_witness",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary.ContinuousSelfConcernGenesis",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/ContinuousSelfConcernGenesis.lean",
        "layer": "L2",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.ContinuousSelfConcernGenesis.realWeightOrder_increasingInOwn_of_pos_on_own",
            "Item12ScopePhaseBoundary.ContinuousSelfConcernGenesis.gradient_weight_linear_lower_bound",
            "Item12ScopePhaseBoundary.ContinuousSelfConcernGenesis.exists_finite_crossing_time",
            "Item12ScopePhaseBoundary.ContinuousSelfConcernGenesis.universal_gradient_genesis_of_increasingInOwn",
            "Item12ScopePhaseBoundary.ContinuousSelfConcernGenesis.replicator_selection_generates_self_concern_dominance",
            "Item12ScopePhaseBoundary.ContinuousSelfConcernGenesis.proxy_overpowering_destroys_self_concern_wall",
            "Item12ScopePhaseBoundary.ContinuousSelfConcernGenesis.steep_discount_horizon_blinds_delayed_return_wall",
            "Item12ScopePhaseBoundary.ContinuousSelfConcernGenesis.zero_return_outside_own_invariant_wall",
            "Item12ScopePhaseBoundary.ContinuousSelfConcernGenesis.continuous_genesis_paramIndep_nonentailment",
            "Item12ScopePhaseBoundary.ContinuousSelfConcernGenesis.trajPrefix_agree_before",
            "Item12ScopePhaseBoundary.ContinuousSelfConcernGenesis.continuous_genesis_finite_prefix_wall",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary.ContinuousNonBinaryCourseMenus",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/ContinuousNonBinaryCourseMenus.lean",
        "layer": "L2",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.ContinuousNonBinaryCourseMenus.contMenuWidens_iff_lt",
            "Item12ScopePhaseBoundary.ContinuousNonBinaryCourseMenus.xOpt_lt_xNE",
            "Item12ScopePhaseBoundary.ContinuousNonBinaryCourseMenus.sum_update_eq",
            "Item12ScopePhaseBoundary.ContinuousNonBinaryCourseMenus.sharedPoolReturn_update_diff",
            "Item12ScopePhaseBoundary.ContinuousNonBinaryCourseMenus.continuous_menu_unique_nash_at_cap",
            "Item12ScopePhaseBoundary.ContinuousNonBinaryCourseMenus.continuous_menu_unique_nash_unconstrained",
            "Item12ScopePhaseBoundary.ContinuousNonBinaryCourseMenus.continuous_menu_widening_nash_obstruction",
            "Item12ScopePhaseBoundary.ContinuousNonBinaryCourseMenus.continuous_n_player_reserve_collapse",
            "Item12ScopePhaseBoundary.ContinuousNonBinaryCourseMenus.continuous_reciprocal_gate_stabilizes_opt_iff",
            "Item12ScopePhaseBoundary.ContinuousNonBinaryCourseMenus.continuous_reciprocal_gate_unique_viable_nash",
            "Item12ScopePhaseBoundary.ContinuousNonBinaryCourseMenus.continuous_independent_menus_never_drop_nash",
            "Item12ScopePhaseBoundary.ContinuousNonBinaryCourseMenus.continuous_menu_finite_prefix_wall",
            "Item12ScopePhaseBoundary.ContinuousNonBinaryCourseMenus.continuous_menu_evaluative_nonentailment",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary.ContinuousStochasticNucleation",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/ContinuousStochasticNucleation.lean",
        "layer": "L2",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.critRadius_pos",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.cntFreeEnergy_continuous",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.cntFreeEnergy_hasDerivAt",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.cntFreeEnergy_deriv_eq",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.cntFreeEnergy_deriv_factored",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.cntFreeEnergy_deriv_at_critRadius",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.cntFreeEnergy_deriv_pos_subcritical",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.cntFreeEnergy_deriv_neg_supercritical",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.barrierHeight_eq",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.barrierHeight_pos",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.cntFreeEnergy_strictMonoOn_subcritical",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.cntFreeEnergy_strictAntiOn_supercritical",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.cntFreeEnergy_supercritical_neg_past_crossing",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.arrheniusRate_pos",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.nucleationNoiseFloor_pos",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.disruptionNoiseCeiling_pos",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.arrheniusRate_strictMono_noise",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.arrheniusRate_strictAnti_barrier",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.frozen_wall_below_threshold",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.frozen_wall_tendsto_zero",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.nucleation_above_floor_iff",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.frozen_wall_traps_subfloor",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.disruption_below_ceiling_iff",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.chaos_wall_breaches_retention",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.living_noise_window_iff",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.living_noise_window_nonempty_iff",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.membrane_tension_reduction_lowers_radius",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.membrane_tension_reduction_lowers_barrier",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.membrane_tension_reduction_raises_escape",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.membrane_tension_reduction_opens_living_window",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.mean_field_unshielded_exposure_collapse_wall",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.nucleationPrefix_agree_before",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.nucleation_finite_prefix_noncertification",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.concrete3dShieldedParams_in_window",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.nucleation_paramIndep_nonentailment",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.nucleation_phase_boundary_master",
            "Item12ScopePhaseBoundary.ContinuousStochasticNucleation.nucleation_concrete_3d_witness",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/ContinuousVolterraOpenCarriers.lean",
        "layer": "L2",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.volterraEchoLoad_nonneg",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.volterraEchoLoad_mono_draw",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.apparentReserve_ge_of_instBalance",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.apparent_balance_collapse_of_echo_exceeds",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.unbounded_kernel_matched_balance_collapse_wall",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.uniformEchoKernel_unbounded",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.apparent_balance_collapse_witness",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.markovWindowProj_safe_eq_tailEcho",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.nonMarkovian_truncation_fiberSplit",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.nonMarkovian_monitor_impossibility",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.nonMarkovian_any_window_fiberSplit_for_unbounded",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.volterraEchoLoad_eq_truncated_add_tail",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.expKernel_tail_sum_eq",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.expKernel_tail_echo_le",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.minSafeWindow_iff_tailBound_le",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.expKernel_safe_truncation_restored",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.expKernel_window_strict_optimality",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.expKernel_safe_window_witness",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.totalCarrierMass_eq_weighted_const",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.birthCarrier_preserves_and_shifts",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.splitCarrier_weighted_sum_eq",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.splitCarrier_preserves_mass_and_volterra",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.mergeCarriers_weighted_sum_eq",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.mergeCarriers_preserves_mass_and_volterra",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.single_split_dilution_floor_breach_wall",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.carrier_config_dilution_pigeonhole_wall",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.iterated_split_dilution_floor_breach_wall",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.volterraPairPrefix_agree_before",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.volterra_finite_prefix_wall",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.volterra_evaluative_nonentailment",
            "Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers.volterra_open_carriers_master_witness",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/CoordinateFreeSpectralBlanket.lean",
        "layer": "L2",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.permuteKernel_refl",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.permuteKernel_mul",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.permuteKernel_symm",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.permuteKernel_nonneg",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.deg_nonneg",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.vol_nonneg",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.vol_add_compl",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.cutFlux_nonneg",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.cutFlux_compl",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.cutFlux_le_vol",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.conductance_nonneg",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.conductance_le_one",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.compl_map_perm",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.deg_permute",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.vol_permute",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.cutFlux_permute",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.conductance_permute_invariant",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.obsB_permute",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.markovStep_permute",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.deg_mul_markovStep",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.obsB_markovStep_sub_obsB",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.obsB_markovStep_drift_le",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.obsB_indSet_eq_one",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.indSet_leakage_eq_conductance",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.indSet_leakage_le_of_conductance_le",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.dirichletEnergy_nonneg",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.volNormSq_nonneg",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.rayleighQuotient_nonneg",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.dirichletEnergy_permute",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.volNormSq_permute",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.rayleighQuotient_permute",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.dirichletEnergy_bipartition",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.dirichletEnergy_indSet",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.volNormSq_indSet",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.rayleighQuotient_indSet",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.centeredMode_orthogonal",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.dirichletEnergy_centeredMode",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.volNormSq_centeredMode",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.centeredMode_rayleigh_eq",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.centeredMode_rayleigh_le_two_mul",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.isExpander_permute",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.expander_no_low_conductance_cut",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.expander_no_low_leakage_boundary",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.expander_centered_rayleigh_lower_bound",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.uniformKernel_symm",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.uniformKernel_nonneg",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.twoClusterKernel_symm",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.twoClusterKernel_nonneg",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.uniformKernel_isExpander",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.twoClusterKernel_values",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.uniformKernel_twoClusterBlock_conductance",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.spectral_blanket_finite_prefix_wall",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.spectral_blanket_evaluative_nonentailment",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.coordinate_free_spectral_blanket_master",
            "Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket.fin4_spectral_blanket_master_witness",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/MicroscopicMarkovNucleation.lean",
        "layer": "L2",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.markovGibbsWeight_pos",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.gibbsWeight_ratio",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.upRate_nonneg",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.downRate_nonneg",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.upRate_le_half",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.downRate_le_half",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.stayRate_nonneg",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.metropolisKernel_nonneg",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.metropolisKernel_sum_mul",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.metropolisKernel_row_sum",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.metropolisKernel_detailed_balance",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.metropolisKernel_gibbs_invariant",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.exactHittingTime_boundary",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.meanHittingTimeFrom_zero",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.meanHittingTimeFrom_boundary",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.exactEdgeIncrement_pos",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.potentialStepSum_pos",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.meanHittingTime_pos",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.exactHittingTime_pos",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.two_mul_meanHittingTime_le_exactHittingTime",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.exactHittingTime_diff_up",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.exactHittingTime_diff_down",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.meanHittingTimeFrom_diff_up",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.meanHittingTimeFrom_diff_down",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.upRate_mul_exactEdgeIncrement",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.downRate_mul_exactEdgeIncrement",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.sum_le_eq_one_add_sum_lt",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.exactHittingTime_solves_poisson",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.exactHittingTime_step_eq",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.meanHittingTimeFrom_solves_poisson",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.freidlin_wentzell_lower_bound",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.freidlin_wentzell_exact_lower_bound",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.freidlin_wentzell_upper_bound",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.sum_range_le_ite_one",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.two_mul_triangular_range_eq",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.freidlin_wentzell_exact_upper_bound",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.microEscapeRate_arrhenius_sandwich",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.exactMicroEscapeRate_arrhenius_sandwich",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.livingTempFloor_pos",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.chaosTempThreshold_pos",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.metastable_timescale_separation",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.living_temp_window_sufficient",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.living_temp_window_nonempty_of_barrier_gap",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.frozen_wall_escape_trapped",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.frozen_wall_microEscape_tendsto_zero",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.chaos_wall_collapse_breaches",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.living_temp_window_iff_noise_window",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.markovTracePrefix_agree_before",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.markov_nucleation_finite_prefix_noncertification",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.concretePotentialN2_fwd_low",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.concretePotentialN2_fwd_high",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.concretePotentialN2_fwd_edge_high",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.concretePotentialN2_rev_low",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.concretePotentialN2_rev_high",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.concretePotentialN3_fwd_low",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.concretePotentialN3_fwd_high",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.concretePotentialN3_fwd_edge_high",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.concretePotentialN3_rev_low",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.concretePotentialN3_rev_high",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.thirty_two_le_exp_five",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.concreteMarkovN2Params_in_window",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.markov_nucleation_paramIndep_nonentailment",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.microscopic_markov_nucleation_master",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.microscopic_markov_concrete_n2_witness",
            "Item12ScopePhaseBoundary.MicroscopicMarkovNucleation.microscopic_markov_concrete_n3_witness",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/CheegerAndPlasticityBifurcation.lean",
        "layer": "L2",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.cheegerConstant_nonneg",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.cheegerConstant_le_one",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.cheegerConstant_le_conductance",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.le_cheegerConstant",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.cheegerConstant_ge_of_isExpander",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.exists_cheeger_minimizer",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.validCuts_nonempty_of_two_pos_deg",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.cheegerConstant_permute_invariant",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.spectralGap_nonneg",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.spectralGap_le_rayleigh",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.spectralGap_le_two_mul_cheegerConstant",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.exists_vol_median",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.mem_insertSorted",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.isNondec_cons",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.isNondec_mem_le",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.isNondec_insertSorted",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.foldr_insertSorted_nondec",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.mem_foldr_insertSorted",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.mem_sortedSqList",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.sortedSqList_nonneg",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.sortedSqList_nondec",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.indSum_eq_zero_of_le",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.indSum_eq_sub",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.pairIndSum_eq_sub",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.pairIndSum_eq_zero_of_le",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.pairIndSum_add_symm",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.coareaVolSum_eq",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.coareaCutSum_eq",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.cheeger_coarea_step",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.cheeger_coarea_le",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.coarea_vol_lower_bound",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.cheeger_nonneg_half_sq_le_dirichlet",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.dirichletEnergy_pos_neg_split_le",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.volNormSq_pos_neg_split_eq",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.volNormSq_sub_const_ge",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.cheeger_lower_bound",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.two_sided_discrete_cheeger_inequality",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.volInner_self_eq_volNormSq",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.lazyBilinear_eq_volInner_lazyStep",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.lazyBilinear_self_eq",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.lazyBilinear_nonneg",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.lazyBilinear_sq_le",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.markovStep_orthogonal",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.lazyStep_orthogonal",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.lazyIter_orthogonal",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.lazyStep_volNormSq_contraction",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.lazyIter_volNormSq_decay",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.lazyIter_cheeger_exponential_mixing",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.obsB_lazyStep_sub_obsB",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.lazyStep_bounds_unit",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.lazyIter_indSet_bounds_unit",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.lazyIter_indSet_obsB_lower",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.markovStep_const",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.lazyStep_sub_const",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.lazyIter_sub_const",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.obsB_sub_const",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.vol_mul_obsB_sq_le_volNormSq",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.lazyIter_centered_trapping_volNormSq",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.vol_eq_intraVol_add_cutFlux",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.plasticityStep_symm",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.plasticityStep_nonneg",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.plasticityStep_permute",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.plasticityIter_closed_form",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.plasticityIter_symm",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.plasticityIter_nonneg",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.cutFlux_plasticityIter",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.intraVol_plasticityIter",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.vol_plasticityIter",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.conductance_plasticityIter_le",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.subcritical_plasticity_symmetry_breaking",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.supercritical_plasticity_anti_clustering",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.meanWeight_nonneg",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.meanWeight_thermalHomogenizeStep",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.thermalHomogenizeIter_closed_form",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.thermalHomogenizeIter_symm",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.thermalHomogenizeIter_nonneg",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.thermalHomogenize_asymmetry_tendsto_zero",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.thermalHomogenize_destroys_blanket_wall",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.uniformKernel_perm_invariant",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.uniformKernel_meanWeight",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.uniformKernel_cheegerConstant",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.fin4_plasticity_bifurcation_values",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.cheeger_bifurcation_finite_prefix_wall",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.cheeger_bifurcation_evaluative_nonentailment",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.cheeger_and_plasticity_bifurcation_master",
            "Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation.fin4_cheeger_and_plasticity_bifurcation_witness",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/ContinuousTimeVolterraAndBranching.lean",
        "layer": "L2",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.apparentReserveCont_ge_of_instBalance",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.apparent_balance_collapse_cont_of_echo_exceeds",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.powerLawKernel_nonneg",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.powerLawSafe_continuous",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.powerLawKernel_antitone_neg_monotoneOn",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.powerLawKernel_intervalIntegrable",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.powerLawKernel_tail_integral_eq",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.powerLawKernel_const_integral_eq",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.powerLawKernel_echo_lower_bound",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.powerLawCollapseTime_pos",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.powerLaw_matched_balance_collapse_at_time",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.powerLaw_matched_balance_collapse_wall",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.powerLaw_const_demand_collapse_witness",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.expKernelCont_nonneg",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.expKernelCont_continuous",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.expKernelCont_tail_integral_eq",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.expKernelCont_tail_echo_le",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.volterraEchoCont_eq_truncated_add_tail",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.minSafeWindowCont_nonneg",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.minSafeWindowCont_iff_tailBound_le",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.expKernelCont_safe_truncation_restored",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.expKernelCont_window_strict_optimality",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.expKernelCont_safe_window_witness",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.tailRampHistory_continuous",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.tailRampHistory_nonneg",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.contWindowProj_zero_eq_tailRamp",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.cont_nonMarkovian_truncation_fiberSplit",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.cont_nonMarkovian_monitor_impossibility",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.powerLaw_any_window_fiberSplit",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.expectedCarriers_zero",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.expectedCarriers_succ",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.expectedCarriers_pos",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.gwVariance_nonneg",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.gwVariance_closed_form",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.critical_gwVariance_eq",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.subcritical_expectedCarriers_tendsto_zero",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.subcritical_gwVariance_tendsto_zero",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.supercritical_expectedCarriers_tendsto_atTop",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.supercritical_ungated_dilution_wall",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.renewalGatedCarriers_pos_and_le_cap",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.renewalGated_share_preserves_floor",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.supercritical_vs_renewalGated_dichotomy",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.contTracePrefix_agree_before",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.contVolterra_finite_prefix_wall",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.contVolterraBranching_evaluative_nonentailment",
            "Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching.continuousTime_volterra_branching_master_witness",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/FirstPrinciplesToKernelBridge.lean",
        "layer": "L2",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.obsB_const_one",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.cutFlux_eq_zero_of_conductance_zero",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.zero_conductance_cut_edges_zero",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.zero_conductance_obsB_lazyStep_eq",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.zero_conductance_modal_closed_and_quotRel",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.positive_conductance_obsB_fiberSplit",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.fin4_spectral_quotient_bridge_witness",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.expKernelCont_safe_window_in_gfp_and_viability",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.powerLaw_collapse_breaches_gfp_and_viability",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.concrete_volterra_gfp_basin_witness",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.micro_temp_window_implies_cnt_living_noise_window",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.membrane_reduction_bridges_micro_and_cnt_windows",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.markov_nucleation_breaks_closed_capture_lock",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.pocketOrbit_innerAirgap_false",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.markov_pocket_viability_and_backflow_dichotomy",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.concrete_markov_closed_capture_escape_witness",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.canonicalFirstPrinciplesDyn_holds",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.first_principles_unified_evaluative_nonentailment",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.first_principles_prefix_noncertification_holds",
            "Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge.first_principles_grand_unification_master",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/NonEquilibriumFlowAndQuasipotential.lean",
        "layer": "L2",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_flux_nonneg",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_flux_pos",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_flux_decomp",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_symFlux_symm",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_curr_antisymm",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_kirchhoff_conservation",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_symFlux_row_sum",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_adjoint_nonneg",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_adjoint_pos",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_adjoint_row_sum",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_adjoint_stationary",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_addRev_nonneg",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_addRev_row_sum",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_addRev_stationary",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_addRev_flux_eq_symFlux",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_addRev_detailed_balance",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_skewPart_flux_eq_curr",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_adjoint_is_pi_adjoint",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_skewPart_inner_zero",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_dirichlet_eq_symFlux",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_dirichlet_addRev_eq",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_dirichlet_nonneg",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_dirichlet_eq_inner",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_multRev_nonneg",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_multRev_row_sum",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_multRev_stationary",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_multRev_detailed_balance",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_multRev_inner_eq",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_mean_apply_eq",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_var_step_identity",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_var_step_nonincrease",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_entropyProd_eq_of_pos",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_two_mul_sub_one_div_add_one_le_log",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_log_mean_ineq",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_entropyProd_nonneg",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_entropyProd_eq_zero_iff",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_currObs_eq_flux_sum",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_activity_nonneg",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_tur_bound",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_zero_dissipation_no_current",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_pathPos_of_all_pos",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_pathProb_pos",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_pathProb_eq_exp_neg_action",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_pathEnd_append",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_pathAction_append",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_mem_pathsExact_iff",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_mem_pathsUpTo_iff",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_mem_validPaths_iff",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_single_step_mem_validPaths",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_validPaths_nonempty_of_one_le",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_quasipotential_triangle",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_revPath_length",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_revPath_end",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_pathAction_revPath_of_db",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_quasipotential_detailed_balance",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_uniformPi_pos",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_cycleKernel_pos",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_cycleKernel_row_sum",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_cycleKernel_stationary",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_cycleObs_antisymm",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_cycleKernel_currObs_eq",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_cycleKernel_entropyProd_pos",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_cycleKernel_lyapunov",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_pathProb_cycleKernel_bound",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_cycleKernel_quasipotential_asymm",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_addRev_cycleKernel_pos",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_addRev_cycleKernel_lyapunov",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_pathProb_addRev_bound",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_cycleKernel_transport_beats_addRev",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_matMul_cycleKernel_eval",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_matMul_addRev_eval",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_cycleKernel_twoStep_eigen_eq",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_cycleKernel_spectral_accel",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_cycleKernel_witness_mode_var",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_finite_prefix_wall",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_evaluative_nonentailment",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.nonequilibrium_flow_quasipotential_master",
            "Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential.ness_fin3_master_witness",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/ContinuousStateLangevinAndNonConvexSGD.lean",
        "layer": "L2",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_dot_comm",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_dot_self",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_normSq_nonneg",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_dot_add_right",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_dot_sub_right",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_dot_smul_left",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_dot_smul_right",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_dot_neg_right",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_normSq_neg",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_normSq_smul",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_normSq_add",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_normSq_sub",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_normSq_parallelogram",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_normSq_sub_le_two_sum",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_omStep_nonneg",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_omAction_nonneg",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_stepWeight_eq_exp_omStep",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_pathWeight_eq_exp_omAction",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_pathWeight_pos",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_girsanov_path_ratio",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_girsanov_same_potential_ratio",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_omStep_eq_dot_add_reverse",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_omStep_ge_dot",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_sum_range_telescope",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_omAction_ge_potential_diff_sub_quad",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_omAction_uphill_barrier_bound",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_omAction_uphill_barrier_lower",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_deterministic_descent_raw",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_deterministic_descent",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_signFlipPairAvg_potential_le",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_expected_descent",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_stepOp_mono_on",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_stepOp_affine",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_pl_one_step_contraction",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_pl_geometric_noise_ball",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_pl_noise_ball_bound",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_isotropic_weights_nonneg",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_isotropic_weights_sum",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_isotropic_expectedNormSq",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_pl_isotropic_noise_ball",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_gdIter_stationary_trapped",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_saddle_gd_amplifies",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_saddle_amplification_hits_shell_aux",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_saddle_amplification_hits_shell",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_saddle_finite_step_escape",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_saddle_exact_time_escape",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_vetoDelta_pos",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_veto_sublevel_viability",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_veto_floor_collapse_barrier",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_quad_gdIter_eq",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_quad_stable_contraction",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_eos_overshoot_wall",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_livingTemp_saddle_escape",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.sgd_livingTemp_noise_ball_sublevel",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_concreteVeto_at_zero",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_concreteVeto_at_one",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_finite_prefix_noncertification",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_concreteLivingParams_holds",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_paramIndep_nonentailment",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.continuous_langevin_nonconvex_sgd_master",
            "Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD.langevin_concrete_living_window_master_witness",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary/DynamicGraphSpectralEmergence.lean",
        "layer": "L2",
        "expected": frozenset({
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_sum_split",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_deg_nonneg",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_vol_nonneg",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_cut_nonneg",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_dirichlet_nonneg",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_volNormSq_nonneg",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_vol_eq_intra_add_cut",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_vol_add_compl",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_cut_compl",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_cut_le_vol",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_conductance_nonneg",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_conductance_le_one",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_permute_valid",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_inter_map_perm",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_sdiff_map_perm",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_deg_permute",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_vol_permute",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_cut_permute",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_conductance_permute",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_dirichlet_permute",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_volNormSq_permute",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_rayleighQuotient_permute",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_totalReserve_permute",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_dirichlet_bipartition",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_centeredMode_orthogonal",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_centeredMode_rayleigh_eq",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_birth_valid",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_birth_totalReserve",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_split_valid",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_split_totalReserve",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_split_deg_daughters",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_split_deg_other",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_split_sets",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_split_cut_and_vol",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_merge_valid",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_merge_totalReserve",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_merge_sum_split",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_merge_dirichlet_pullback",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_volNormSq_merge_le",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_merge_rayleigh_contraction",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_merge_cut_together_in",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_merge_cut_together_out",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_plasticityStep_valid",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_plasticityStep_cut_and_vol",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_budding_blanket_preservation",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_wall_oversplit_dilution",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_daughter_escapeRatio_eq",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_singleton_conductance_eq_one",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_wall_weak_sibling_fragmentation",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_seed2_valid",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_step1Split_active",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_twoBlanket_active",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_twoBlanket_valid",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_twoBlanket_weight_eval",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_twoBlanket_spectral_separation",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_twoBlanket_vol_cut_intra",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_deg_mul_markovStep",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_obsB_markovStep_sub",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_obsB_lazyStep_sub",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_obsB_const_one",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_obsB_indSet_eq_one",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_zero_cut_modal_closed",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_positive_cut_fiberSplit",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_concrete_kernel_bridge",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_tracePrefix_agree_before",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_finite_prefix_wall",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynGraph_evaluative_nonentailment",
            "Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence.dynamic_graph_spectral_emergence_master",
        }),
    },
    {
        "mod": "Item12ScopePhaseBoundary",
        "rel": "item12-scope-phase-boundary/Item12ScopePhaseBoundary.lean",
        "layer": "L2",
        "expected": frozenset(),
    },
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments_lexical(src: str) -> str:
    """State-machine comment & string stripper preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == '"':
                in_string = True
                i += 1
            else:
                out.append(ch)
                i += 1
    require(block_depth == 0, "Unclosed block comment in Lean source")
    require(not in_string, "Unclosed string literal in Lean source")
    return "".join(out)


def scan_source(
    path: Path,
    forbidden_imports: tuple[str, ...],
    forbidden_tokens: tuple[str, ...] = L1_FORBIDDEN_TOKENS,
) -> None:
    text = path.read_text(encoding="utf-8")
    require(HOME_PATH_NEEDLE not in text, f"Absolute home path found in {path.name}")
    code = strip_comments_lexical(text)
    for pat in forbidden_tokens:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {m.group(0) if m else ''!r} ({pat!r}) in {path.name}")
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code):
        mod = m.group(1)
        for bad in forbidden_imports:
            require(
                not (mod == bad or mod.startswith(bad + ".")),
                f"Forbidden import {mod!r} in {path.name}",
            )


def check_python_hygiene() -> None:
    for py_path in sorted(HERE.glob("*.py")):
        src = py_path.read_text(encoding="utf-8")
        require(HOME_PATH_NEEDLE not in src, f"Absolute home path found in {py_path.name}")
        tree = ast.parse(src, filename=str(py_path))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        require(not asserts, f"Bare assert found in {py_path.name}")


def check_anti_drift_on_package(
    lean_files: list[tuple[str, str]],
    check_expected: bool = True,
) -> dict[str, int]:
    if str(REPO_ROOT) not in sys.path:
        sys.path.insert(0, str(REPO_ROOT))
    from tools.research.tests import test_anti_drift_gates as gates  # noqa: E402

    theorems = gates.scan_theorems(lean_files)
    decls = gates.scan_declarations(lean_files)

    u_hits = gates.find_underscore_premises(theorems)
    require(not u_hits, f"Gate 2 unused underscore premises: {sorted(u_hits)}")

    fw2_hits = gates.find_empty_firewall2(theorems)
    require(not fw2_hits, f"Gate 3a empty Firewall-2 signatures: {fw2_hits}")

    tup_hits = gates.find_tuple_conjunctions(theorems)
    require(not tup_hits, f"Gate 3b pure tuple conjunctions: {sorted(tup_hits)}")

    fw_bp = gates.find_new_firewall_boilerplate(decls)
    require(not fw_bp, f"Gate 3c firewall boilerplate declarations: {sorted(fw_bp)}")

    mkt_hits: list[tuple[str, list[str]]] = []
    redef_hits: list[str] = []
    for d in decls:
        short = d.full_name.rsplit(".", 1)[-1]
        words = {w.lower() for w in re.findall(r"[A-Z]?[a-z]+|[A-Z]+(?=[A-Z]|$)", short)}
        bad = sorted(words & MARKET_WORDS)
        if bad:
            mkt_hits.append((d.full_name, bad))
        if short in FORBIDDEN_REDEF_NAMES or short.startswith("FinitePrefix"):
            redef_hits.append(d.full_name)
    require(not mkt_hits, f"Forbidden MARKET_WORDS identifiers: {mkt_hits}")
    require(not redef_hits, f"Forbidden primitive redefinitions (FiberSplit/ParamIndep/FinitePrefix*): {redef_hits}")

    root_text = (HERE / "Item12ScopePhaseBoundary.lean").read_text(encoding="utf-8")
    require(len(SCOPE) >= 80, "Gate 4 SCOPE too short")
    require(
        bool(gates.LIMITATION_RE.search(SCOPE + "\n" + root_text[:4000])),
        "Gate 4 missing explicit limitations / failure walls",
    )

    if check_expected:
        thm_names = {t.full_name for t in theorems}
        for spec in MODULE_SPECS:
            missing = set(spec["expected"]) - thm_names
            require(not missing, f"Expected theorems missing from {spec['mod']}: {sorted(missing)}")

    return {
        "theorems": len(theorems),
        "declarations": len(decls),
    }


def run_lean_cmd(args: list[str], extra_lean_path: Path | None = None) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["BECOMING_LEAN_SLOTS"] = "1"
    env["BECOMING_JOBS"] = "1"
    if extra_lean_path is not None:
        cmd = [
            "lake",
            f"+{TOOLCHAIN}",
            "env",
            "sh",
            "-c",
            f'LEAN_PATH="{extra_lean_path}:$LEAN_PATH" exec lean "$@"',
            "sh",
            *args,
        ]
    else:
        cmd = ["lake", f"+{TOOLCHAIN}", "env", "lean", *args]
    return subprocess.run(
        cmd,
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )


def is_compiler_helper(name: str, kind: str, has_decl_range: bool, parent_is_induct: bool) -> bool:
    if kind in ("ctor", "recursor"):
        return True
    if has_decl_range:
        return False
    if parent_is_induct and any(name.endswith(sfx) for sfx in COMPILER_SUFFIXES):
        return True
    if any(mark in name for mark in INTERNAL_SPLITTER_MARKERS):
        return True
    return False


def compile_and_audit_module(
    source_path: Path,
    mod_name: str,
    allowed_authored: frozenset[str],
    allowed_compiler: frozenset[str],
    forbidden_imports: tuple[str, ...],
    forbidden_tokens: tuple[str, ...],
    expected_theorems: frozenset[str],
    extra_lean_paths: list[Path] | None = None,
    staging_dir: Path | None = None,
) -> dict:
    """Compile unmodified `source_path` to a temp `.olean` under dotted path and audit via Lean kernel."""
    scan_source(source_path, forbidden_imports, forbidden_tokens=forbidden_tokens)
    ctx = (
        contextlib.nullcontext(str(staging_dir))
        if staging_dir is not None
        else tempfile.TemporaryDirectory(prefix="_it12_olean_", dir=str(HERE))
    )
    with ctx as td:
        tmp_dir = Path(td)
        parts = mod_name.split(".")
        olean_path = tmp_dir.joinpath(*parts).with_suffix(".olean")
        olean_path.parent.mkdir(parents=True, exist_ok=True)
        lp = ":".join([str(tmp_dir)] + [str(p) for p in (extra_lean_paths or [])])
        comp = run_lean_cmd(
            ["-DwarningAsError=true", "-o", str(olean_path), str(source_path)],
            extra_lean_path=Path(lp),
        )
        require(
            comp.returncode == 0,
            f"Compile failed for {source_path.name}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
        )
        require(
            "warning:" not in (comp.stdout + comp.stderr).lower(),
            f"Unexpected Lean warning in {source_path.name}:\n{comp.stdout}\n{comp.stderr}",
        )

        safe_tag = "_".join(parts)
        audit_driver = tmp_dir / f"{safe_tag}EnvAudit.lean"
        audit_driver.write_text(
            f"""import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import {mod_name}

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{mod_name} | throwError "missing module {mod_name}"
  if h : idx.toNat < env.header.moduleData.size then
    for imp in (env.header.moduleData[idx.toNat]'h).imports do
      IO.println s!"AUDIT_IMPORT\\t{{imp.module}}"
  let mut nameToIdx : Lean.NameMap Nat := {{}}
  for i in [:env.header.moduleNames.size] do
    if hi : i < env.header.moduleNames.size then
      nameToIdx := nameToIdx.insert (env.header.moduleNames[i]'hi) i
  let mut visited : Array Bool := Array.replicate env.header.moduleNames.size false
  let mut queue : List Nat := [idx.toNat]
  visited := visited.set! idx.toNat true
  while !queue.isEmpty do
    match queue with
    | [] => break
    | cur :: rest =>
      queue := rest
      if hcur : cur < env.header.moduleData.size then
        for imp in (env.header.moduleData[cur]'hcur).imports do
          if let some ni := nameToIdx.find? imp.module then
            if hni : ni < visited.size then
              if !visited[ni]'hni then
                visited := visited.set! ni true
                IO.println s!"AUDIT_TRANS_IMPORT\\t{{imp.module}}"
                queue := ni :: queue
          else
            IO.println s!"AUDIT_TRANS_IMPORT\\t{{imp.module}}"
  for (name, cinfo) in env.constants.map₁.toList do
    if env.getModuleIdxFor? name == some idx then
      let axs ← liftCoreM <| Lean.collectAxioms name
      let dr ← liftCoreM <| findDeclarationRanges? name
      let parentIsInduct : Bool :=
        match env.find? name.getPrefix with
        | some (.inductInfo _) => true
        | _ =>
          match env.find? name.getPrefix.getPrefix with
          | some (.inductInfo _) => true
          | _ => false
      let isExt := Lean.isExtern env name
      let isImpl := (Lean.Compiler.getImplementedBy? env name).isSome
      let isUns := cinfo.isUnsafe
      let axStr := String.intercalate "," (axs.toList.map Name.toString)
      let kind := match cinfo with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "def"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "ctor"
        | .recInfo _ => "recursor"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quot"
      IO.println s!"AUDIT_CONST\\t{{kind}}\\t{{name}}\\t{{dr.isSome}}\\t{{parentIsInduct}}\\t{{isExt}}\\t{{isImpl}}\\t{{isUns}}\\t{{axStr}}"
""",
            encoding="utf-8",
        )
        proc = run_lean_cmd([str(audit_driver)], extra_lean_path=Path(lp))
        require(
            proc.returncode == 0,
            f"Lean full-env audit failed on {source_path.name}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )

        header_imports: list[str] = []
        transitive_imports: set[str] = set()
        authored_theorems: dict[str, list[str]] = {}
        authored_defs: dict[str, list[str]] = {}
        compiler_helpers: dict[str, list[str]] = {}
        total_env_constants = 0
        for line in proc.stdout.splitlines():
            if line.startswith("AUDIT_IMPORT\t"):
                imp = line.split("\t", 1)[1].strip()
                header_imports.append(imp)
                for bad in forbidden_imports:
                    require(
                        not (imp == bad or imp.startswith(bad + ".")),
                        f"Kernel header import violation {imp!r} in {source_path.name}",
                    )
            elif line.startswith("AUDIT_TRANS_IMPORT\t"):
                imp = line.split("\t", 1)[1].strip()
                transitive_imports.add(imp)
                for bad in forbidden_imports:
                    require(
                        not (imp == bad or imp.startswith(bad + ".")),
                        f"Transitive kernel import violation {imp!r} in {source_path.name}",
                    )
            elif line.startswith("AUDIT_CONST\t"):
                total_env_constants += 1
                parts_c = line.split("\t")
                require(len(parts_c) == 9, f"Malformed AUDIT_CONST line: {line}")
                _, kind, name, dr_str, pind_str, is_ext_str, is_impl_str, is_uns_str, ax_str = parts_c
                has_dr = dr_str == "true"
                parent_is_induct = pind_str == "true"
                require(is_ext_str != "true", f"Forbidden @[extern] constant {name} in {source_path.name}")
                require(is_impl_str != "true", f"Forbidden @[implemented_by] constant {name} in {source_path.name}")
                require(is_uns_str != "true", f"Forbidden unsafe constant {name} in {source_path.name}")
                axs = sorted([a for a in ax_str.split(",") if a])
                require(kind not in ("axiom", "opaque"), f"Forbidden {kind} declaration {name} in {source_path.name}")
                if is_compiler_helper(name, kind, has_dr, parent_is_induct):
                    extra = set(axs) - set(allowed_compiler)
                    require(not extra, f"Disallowed axioms {sorted(extra)} on compiler helper {name}")
                    compiler_helpers[name] = axs
                else:
                    extra = set(axs) - set(allowed_authored)
                    require(
                        not extra,
                        f"Disallowed axioms {sorted(extra)} on authored {kind} {name} (allowed={sorted(allowed_authored)})",
                    )
                    if kind == "theorem":
                        authored_theorems[name] = axs
                    else:
                        authored_defs[name] = axs

        missing = expected_theorems - set(authored_theorems.keys())
        require(not missing, f"Expected theorems missing from environment in {source_path.name}: {sorted(missing)}")

        return {
            "header_imports": sorted(header_imports),
            "transitive_import_count": len(transitive_imports),
            "total_env_constants": total_env_constants,
            "authored_theorem_count": len(authored_theorems),
            "authored_def_and_type_count": len(authored_defs),
            "compiler_helper_count": len(compiler_helpers),
            "authored_theorems": dict(sorted(authored_theorems.items())),
            "authored_defs": dict(sorted(authored_defs.items())),
            "declarations": (
                [{"name": k, "kind": "theorem", "axioms": v} for k, v in sorted(authored_theorems.items())]
                + [{"name": k, "kind": "definition", "axioms": v} for k, v in sorted(authored_defs.items())]
            ),
            "authored_union_axioms": sorted(
                {a for axs in list(authored_theorems.values()) + list(authored_defs.values()) for a in axs}
            ),
            "compiler_helpers_with_axioms": dict(sorted((k, v) for k, v in compiler_helpers.items() if v)),
        }


def run_tampers(force_static_only: bool = False) -> bool:
    tamper_script = HERE / "test_item12_scope_phase_boundary_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    env = dict(os.environ)
    if force_static_only:
        env["EXACT_LEAN"] = "0"
    else:
        env.pop("EXACT_LEAN", None)
        env["LEAN_NUM_THREADS"] = "1"
        env["BECOMING_LEAN_SLOTS"] = "1"
        env["BECOMING_JOBS"] = "1"
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-m", "unittest", str(tamper_script), "-v"],
        cwd=str(HERE),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    require(
        proc.returncode == 0,
        f"Negative tamper suite failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
    )
    return True


def run_static_only(skip_tampers: bool = False, require_all: bool = False) -> int:
    check_python_hygiene()
    root_path = HERE / "Item12ScopePhaseBoundary.lean"
    require(root_path.exists(), f"Missing {root_path}")

    lean_files: list[tuple[str, str]] = []
    sha_map: dict[str, str] = {}
    scanned: list[str] = []
    missing_mods: list[str] = []

    for spec in MODULE_SPECS:
        src_path = LEAN_ROOT / spec["rel"]
        if not src_path.exists():
            if require_all or spec["mod"] == "Item12ScopePhaseBoundary":
                require(False, f"Missing {src_path}")
            missing_mods.append(spec["mod"])
            continue
        is_l1 = spec["layer"] == "L1"
        forb_imp = CORE_FORBIDDEN_IMPORTS if is_l1 else PHASE_FORBIDDEN_IMPORTS
        forb_tok = L1_FORBIDDEN_TOKENS if is_l1 else COMMON_FORBIDDEN_TOKENS
        scan_source(src_path, forb_imp, forbidden_tokens=forb_tok)
        lean_files.append((spec["rel"], src_path.read_text(encoding="utf-8")))
        sha_map[spec["mod"]] = sha256_file(src_path)
        scanned.append(spec["mod"])

    counts = check_anti_drift_on_package(lean_files, check_expected=(len(missing_mods) == 0))
    tampers_ok = False if skip_tampers else run_tampers(force_static_only=True)
    print(json.dumps({
        "mode": "static-only",
        "phase": "phase-1-EXACT_LEAN=0",
        "status": "passed",
        "python_optimize": bool(sys.flags.optimize),
        "tampers_checked": tampers_ok,
        "scanned_modules": scanned,
        "missing_submodules": missing_mods,
        "theorem_count": counts["theorems"],
        "declaration_count": counts["declarations"],
        "source_sha256": sha_map,
    }, ensure_ascii=False, indent=2))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--with-tampers", action="store_true", help="Run negative tamper suite (default on)")
    ap.add_argument("--skip-tampers", action="store_true")
    ap.add_argument("--check-only", action="store_true")
    ap.add_argument(
        "--static-only",
        action="store_true",
        help="Run lexical/import/anti-drift scan + non-Lean tampers without invoking Lean",
    )
    ap.add_argument(
        "--require-all",
        action="store_true",
        help="In --static-only mode, require all 19 submodules + root barrel to exist on disk",
    )
    args = ap.parse_args()

    if args.static_only or os.environ.get("EXACT_LEAN") == "0":
        return run_static_only(skip_tampers=args.skip_tampers, require_all=args.require_all)

    check_python_hygiene()
    root_path = HERE / "Item12ScopePhaseBoundary.lean"
    out_path = HERE / "item12-scope-phase-boundary-verification.json"
    require(root_path.exists(), f"Missing {root_path}")

    lean_files: list[tuple[str, str]] = []
    modules_out: list[dict] = []
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0

    with tempfile.TemporaryDirectory(prefix="_it12_olean_", dir=str(HERE)) as shared_td:
        shared_dir = Path(shared_td)
        for spec in MODULE_SPECS:
            mod_name = spec["mod"]
            src_path = LEAN_ROOT / spec["rel"]
            require(src_path.exists(), f"Missing {src_path}")
            is_l1 = spec["layer"] == "L1"
            forb_imp = CORE_FORBIDDEN_IMPORTS if is_l1 else PHASE_FORBIDDEN_IMPORTS
            forb_tok = L1_FORBIDDEN_TOKENS if is_l1 else COMMON_FORBIDDEN_TOKENS
            scan_source(src_path, forb_imp, forbidden_tokens=forb_tok)
            lean_files.append((spec["rel"], src_path.read_text(encoding="utf-8")))
            audit = compile_and_audit_module(
                src_path,
                mod_name,
                allowed_authored=frozenset() if is_l1 else STANDARD_AXIOMS,
                allowed_compiler=frozenset({"propext"}) if is_l1 else STANDARD_AXIOMS,
                forbidden_imports=forb_imp,
                forbidden_tokens=forb_tok,
                expected_theorems=spec["expected"],
                staging_dir=shared_dir,
            )
            sha = sha256_file(src_path)
            modules_out.append({
                "module": mod_name,
                "file": spec["rel"],
                "sha256": sha,
                "layer": spec["layer"],
                "layer_role": "L1-zero-axiom-core" if is_l1 else "L2-mathlib-phase-transitions",
                "axiom_policy": (
                    "zero-axiom-authored (Init-only; zero transitive Mathlib)"
                    if is_l1
                    else "standard-mathlib"
                ),
                **audit,
            })
            source_paths[mod_name] = spec["rel"]
            source_sha256[mod_name] = sha
            total_thms += audit["authored_theorem_count"]
            total_defs += audit["authored_def_and_type_count"]

    check_anti_drift_on_package(lean_files, check_expected=True)
    tampers_ok = False if args.skip_tampers else run_tampers(force_static_only=False)

    if args.check_only:
        require(out_path.exists(), f"--check-only requires existing receipt {out_path}")
        committed = json.loads(out_path.read_text(encoding="utf-8"))
        require(committed.get("status") == "passed", "Committed receipt status != passed")
        require(committed.get("tampers_checked") is True, "Committed receipt tampers_checked != True")
        require(committed.get("scope") == SCOPE, "Committed receipt scope differs from checker SCOPE")
        require(committed.get("modules") == modules_out, "Committed receipt modules differ from live kernel audit")
        require(HOME_PATH_NEEDLE not in json.dumps(committed), "Absolute home path found in committed receipt")
        print(json.dumps({
            "mode": "check-only",
            "status": "passed",
            "python_optimize": bool(sys.flags.optimize),
            "tampers_checked": tampers_ok,
            "total_authored_theorems": total_thms,
            "receipt_preserved": True,
        }, ensure_ascii=False, indent=2))
        return 0

    receipt = {
        "schema_version": 3,
        "package": "Item12ScopePhaseBoundary",
        "bridge_module": "Item12ScopePhaseBoundary",
        "row": "IT12",
        "status": "passed",
        "python_optimize": bool(sys.flags.optimize),
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "tampers_checked": tampers_ok,
        "scope": SCOPE,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "modules": modules_out,
        "total_authored_theorems": total_thms,
        "total_authored_declarations": total_thms + total_defs,
    }
    out_path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "mode": "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "tampers_checked": receipt["tampers_checked"],
        "total_authored_theorems": total_thms,
        "total_authored_declarations": receipt["total_authored_declarations"],
        "receipt": str(out_path),
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
